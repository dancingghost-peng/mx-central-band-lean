import Route69
import Log68
open Finset Filter
noncomputable section
namespace MX70
open MX MX66 MX66G MX66J
open MX48 (Qs)
open scoped FourierTransform Classical
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
variable {H d X q n k j c L : ℕ} {s : MX66.Scene} {r : ℤ}

theorem phase (hq : 1 < q) (hn : n.Coprime q) (h : ℤ) :
    (𝐞 ((h:ℝ)*MX19.root X q (n%q)/q):ℂ) =
    (𝐞 ((h:ℝ)*(Int.gcdA (n:ℤ) (q:ℤ)*(X:ℤ):ℤ)/q):ℂ) := by
  obtain ⟨t,ht⟩ := MX19.actual_root (n:=n) (X:=X) hq
    (mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by omega)),(MX54.cpp ..).mpr hn⟩)
  have hg : Int.gcd (n:ℤ) (q:ℤ) = 1 := by simpa [Int.gcd] using hn.gcd_eq_one
  have e := Int.gcd_eq_gcd_ab (n:ℤ) (q:ℤ)
  rw [hg] at e
  let a := MX19.root X q (n%q)
  let u := Int.gcdA (n:ℤ) q
  let v := Int.gcdB (n:ℤ) q
  have he : (a:ℤ)-u*X = (q:ℤ)*(u*t+v*a) := by
    change (n:ℤ)*a-X=q*t at ht
    change 1=(n:ℤ)*u+q*v at e
    linear_combination u*ht + (a:ℤ)*e
  have he' : (a:ℝ)-u*X = (q:ℝ)*(u*t+v*a) := by exact_mod_cast he
  let z := h*(u*t+v*a)
  conv_rhs => rw [← MX19.character_period _ z]
  have hq' : (q:ℝ) ≠ 0 := by positivity
  congr 2
  change (h:ℝ)*a/q = (h:ℝ)*((u*X:ℤ):ℝ)/q + ((h*(u*t+v*a):ℤ):ℝ)
  push_cast
  field_simp
  linear_combination (h:ℝ)*he'

def factor (s : Scene) : ℂ := (s.M.n:ℂ)/s.Q.n
def wave (s : Scene) (q n : ℕ) (h : ℤ) :=
  (s.Q.val q:ℂ)*MX19.freqTerm s.M.test q (MX19.root s.X q (n%q)) h

theorem leg_eq (hq : 1 < q) (hn : n.Coprime q) (hr : r ≠ 0) (hc : 0 < c)
    (he : (n:ℤ)-(k:ℤ)*j = r*c*q) (hg : s.guard r k n j c) (h : ℤ) :
    wave s q n h = factor s * s.leg r k n j c h := by
  have nz : r*(c:ℤ) ≠ 0 := mul_ne_zero hr (by positivity)
  simp only [wave,MX19.freqTerm,phase hq hn,Scene.leg,he,Int.mul_ediv_cancel_left _ nz,
    if_pos hg,Int.cast_natCast,MX49.fQ,MX48.Scale.val,factor,
    MX49.inv_exact (show 1 ≤ (q:ℝ) by exact_mod_cast (show 1 ≤ q by omega)),
    Complex.ofReal_inv,Complex.ofReal_div,Complex.ofReal_natCast]
  simp only [div_eq_mul_inv]
  have hp := s.Q.pos
  have hm := s.M.pos
  have h1 : (s.M.n:ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have h2 : (s.Q.n:ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  field_simp [h1,h2]
  <;> ring
end MX70
