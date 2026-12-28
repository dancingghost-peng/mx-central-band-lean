import Row60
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
variable (s : Lane) {H : ℕ}
def slope := (s.K.n:ℝ)*(s.J₁-(s.J₂:ℝ))/(s.r*s.e*s.Q.n)
def active := |s.slope| ≤ 12

theorem inactive {x : MX59.Pair} {y t : ℝ} (ho : s.c ≤ s.e)
    (hy : 1 ≤ 2*y) (ha : ¬s.active) : (s.p x).weight y t = 0 := by
  by_cases ht : t ∈ Set.Icc (0:ℝ) 5
  · have hp : 0 < (s.e:ℝ) := by exact_mod_cast s.he
    have hw : (s.p x).w ∈ Set.Icc (0:ℝ) 1 := by
      change (s.c:ℝ)/s.e ∈ Set.Icc (0:ℝ) 1
      exact ⟨by positivity, (div_le_one hp).mpr (by exact_mod_cast ho)⟩
    have hz : one.bump ((s.p x).w*t+(s.p x).d*y)=0 := by
      apply one.vanishes
      by_contra hn
      apply ha
      apply shift_size hy ht hw
      simp only [one,Nat.cast_one] at hn
      change (s.p x).w*t+(s.p x).d*y ∈ Set.Icc (0:ℝ) 5
      constructor <;> push Not at hn <;> linarith
    simp [Ax.weight,MX49.wave,densityQ,hz]
  exact (s.p x).zero y t ht

def part (x : MX59.Pair) (k : ↥s.good) :=
  let hk := (s.basic (mem_filter.mp k.property).1).1
  s.coeff*(s.K.val k.val:ℂ)*original k.val s.P s.B s.origin s.r s.V (s.points k.val) (s.raw x hk)
def total := ∑ x ∈ s.E, ∑ k : ↥s.good, s.part x k

theorem off (ho : s.c ≤ s.e) (ha : ¬s.active) : s.total=0 := by
  apply sum_eq_zero
  intro x _
  apply sum_eq_zero
  intro k _
  unfold part MX59.original
  dsimp only
  apply mul_eq_zero_of_right
  apply sum_eq_zero
  intro t _
  split
  · rename_i hn
    have hh := s.sample x (s.basic (mem_filter.mp k.property).1).1 t hn
    have he := s.inactive (x:=x) (t:=(t+k.val*s.σ)/s.Y) ho
      (s.ratio (mem_filter.mp k.property).1).1 ha
    rcases hh with h|⟨u,v,w,_,hF,hG⟩
    · exact h.1
    rw [hF]
    have hnz : (𝐞 (u.realPart-v.realPart):ℂ) ≠ 0 := by
      intro h
      have hm := Circle.norm_coe (𝐞 (u.realPart-v.realPart))
      rw [h,norm_zero] at hm
      norm_num at hm
    exact mul_eq_zero_of_left ((mul_eq_zero.mp (hG.symm.trans he)).resolve_right hnz) _
  · rfl

theorem hbound {x : ℕ} (hx : x ∈ s.axesSet) : |(s.h x:ℝ)| ≤ s.U := by
  simp only [axesSet,mem_erase,mem_range] at hx
  rw [←Int.cast_abs]
  suffices |s.h x| ≤ (s.U:ℤ) by exact_mod_cast this
  rw [abs_le,h,direction];split <;> omega

theorem jets {L : ℝ} (hl : 1 ≤ L) (ho : s.c ≤ s.e) (hd : s.active)
    (ha : (s.K.n:ℝ)*s.J₁/s.N.n ≤ 12)
    (hb : |(s.r:ℝ)*s.c*s.Q.n/s.N.n| ≤ 64)
    (hu : (s.M.n:ℝ)*s.U/s.Q.n ≤ L)
    (hs : ∀ j ∈ ({s.J₁,s.J₂} : Finset ℕ), (s.U:ℝ)*(s.A*s.V:ℝ)/s.Q.n/(s.K.n*j) ≤ L)
    (x : MX59.Pair) (hx : x ∈ s.E) : (s.p x).Small L := by
  obtain ⟨hx,hy⟩ := mem_product.mp (mem_filter.mp hx).1
  have he := s.he
  have left (m : ℕ) (h : m ∈ s.axesSet) : |(s.M.n:ℝ)*s.h m/s.Q.n| ≤ L := by
    simp only [abs_div,abs_mul,Nat.abs_cast]
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (s.hbound h) (by positivity)) (by positivity)).trans hu
  have last (m j : ℕ) (h : m ∈ s.axesSet) (hj : j ∈ ({s.J₁,s.J₂} : Finset ℕ)) :
      |(s.h m:ℝ)*(s.A*s.V:ℝ)/s.Q.n/(s.K.n*j)| ≤ L := by
    simp only [abs_div,abs_mul,Nat.abs_cast]
    apply le_trans _ (hs _ hj)
    gcongr;exact s.hbound h
  refine ⟨hl,?_,hb,hd,?_,left _ hx,left _ hy,last _ _ hx (by simp),last _ _ hy (by simp)⟩
  · change |(s.K.n:ℝ)*s.J₁/s.N.n| ≤ _
    rwa [abs_of_nonneg (by positivity)]
  · change |(s.c:ℝ)/s.e| ≤ _
    rw [abs_of_nonneg (by positivity),div_le_iff₀ (by positivity)]
    linarith [show (s.c:ℝ) ≤ s.e by exact_mod_cast ho]
end Lane

end MX60
