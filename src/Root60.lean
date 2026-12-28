import Lane60
open Finset Filter
noncomputable section
namespace MX60
open MX59 MX49
open MX MX18 MX19 MX19.Estimate MX19.Estimate.Spec MX58
open scoped FourierTransform ContDiff Classical SchwartzMap
open Real MeasureTheory FourierTransform
set_option autoImplicit false
set_option maxHeartbeats 5400000
set_option maxRecDepth 18000

namespace Lane
variable (s : Lane) {k : ℕ} {t : ℤ}

theorem div_row {c J : ℕ} {b : ℤ} (hd : c ∣ s.B) (hb : (c:ℤ) ∣ b)
    (he : s.origin = J+s.r*b) :
    s.r*c ∣ s.n k t-(k:ℤ)*J := by
  obtain ⟨z,hz⟩ := hb
  obtain ⟨w,hw⟩ := Int.natCast_dvd_natCast.mpr hd
  refine ⟨k*z+s.V*w*t,?_⟩
  unfold n position
  rw [he,hz,hw]
  ring

def path {J c l : ℕ} (hk : 0 < k) (hn : IsCoprime (s.n k t) ((k*s.P:ℕ):ℤ))
    (hJ : 1 < J) (hp : s.P = J*l) (hd : s.r*c ∣ s.n k t-(k:ℤ)*J) (h : ℤ) :
    Side s.r s.V s.A (k*s.P:ℕ) (s.n k t) := by
  let m := (k:ℤ)*J
  let z := s.n k t
  let q := (z-m)/(s.r*c)
  have hq : z=m+s.r*c*q := by
    unfold q z m
    rw [Int.mul_ediv_cancel' hd];ring
  have hv : ((k*s.P:ℕ):ℤ) = m*l := by rw [hp];unfold m;push_cast;ring
  have hm : IsCoprime z m := hn.of_isCoprime_of_dvd_right ⟨_,hv⟩
  have hc : IsCoprime z q := by
    obtain ⟨a,b,h⟩ := hm
    exact ⟨a+b,-b*s.r*c,by linear_combination h + b*hq⟩
  have hz : q ≠ 0 := by
    intro he
    rw [he,mul_zero,add_zero] at hq
    rw [hq,Int.isCoprime_iff_nat_coprime,Nat.coprime_iff_gcd_eq_one,Nat.gcd_self] at hm
    simp [m] at hm
    have := Nat.le_mul_of_pos_left J hk
    omega
  refine ⟨q,c,m,l,h,Int.gcdA z q*s.A*s.V,hq,?_,hz,hv⟩
  change q ∣ z*(Int.gcdA z q*s.A*s.V)-s.A*s.V
  have hg : Int.gcd z q = 1 := Int.isCoprime_iff_nat_coprime.mp hc
  have e := Int.gcd_eq_gcd_ab z q
  rw [hg,Nat.cast_one] at e
  exact ⟨-Int.gcdB z q*s.A*s.V,by linear_combination - (s.A:ℤ)*s.V*e⟩

def leftSide (hk : 0 < k) (hn : IsCoprime (s.n k t) ((k*s.P:ℕ):ℤ)) (x : MX59.Pair) :=
  s.path hk hn s.large₁ s.first (s.div_row s.dc s.left rfl) (s.h x.1)
def rightSide (hk : 0 < k) (hn : IsCoprime (s.n k t) ((k*s.P:ℕ):ℤ)) (x : MX59.Pair) :=
  s.path hk hn s.large₂ s.last (s.div_row s.de s.right s.crt) (s.h x.2)

def points (k : ℕ) : Finset ℤ := Icc ⌈-(k:ℝ)*s.σ⌉ ⌊5*s.Y-k*s.σ⌋

theorem outside (x : MX59.Pair) (k : ℕ) (y : ℝ) {t : ℤ} (ht : t ∉ s.points k) :
    ((s.p x).test y).f ((t+k*s.σ)/s.Y) = 0 := by
  apply Ax.zero
  intro he
  apply ht
  rw [points,mem_Icc,Int.ceil_le,Int.le_floor]
  obtain ⟨h₁,h₂⟩ := Set.mem_Icc.mp he
  rw [le_div_iff₀ s.posY] at h₁
  rw [div_le_iff₀ s.posY] at h₂
  constructor <;> linarith
end Lane

end MX60
