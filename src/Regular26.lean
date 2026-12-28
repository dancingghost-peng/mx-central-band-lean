import Drappeau26
open Finset
open MeasureTheory Real FourierTransform
open scoped FourierTransform ContDiff
noncomputable section
namespace MX19
set_option autoImplicit false
set_option maxHeartbeats 2200000
open MX18
open Filter
open MX
open scoped Classical
namespace Estimate

namespace Spec

variable {q X : ℕ} {T K η : ℝ} {f : Forms q}
def regular (K T η : ℝ) (X : ℕ) := 32*K*(X:ℝ)^η*T^2
theorem Drappeau.dyadic (a : Drappeau f T K η) (hx : 1 ≤ X) :
    Dyadic f.family (regular K T η X) X := by
  have ht := a.ht
  have hk := a.hk
  have he := a.he
  refine ⟨by unfold regular; positivity,?_⟩
  intro s v N hn hs hm
  rcases s.eq_empty_or_nonempty with rfl|⟨i,hi⟩
  · simp [col,lsPrice]
  have ps (n : ℕ) (h : n ∈ s) : 0 < n := by
    have h' := (hs n h).1
    exact_mod_cast (by linarith : (0:ℝ) < n)
  apply (a.restrict s v ps).trans
  apply (mul_le_mul_of_nonneg_left (a.prop47 s v N hn hs) (by norm_num : (0:ℝ) ≤ 2)).trans
  rw [← mul_assoc,lsPrice]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have hs' : N ≤ ((s.sup id:ℕ):ℝ) :=
    (hs i hi).1.le.trans (Nat.cast_le.mpr (le_sup (f:=id) hi))
  have hn' : 0 ≤ N := by linarith
  have hm' : N ≤ (X:ℝ) := hs'.trans (Nat.cast_le.mpr hm)
  have h₁ : 1 ≤ (X:ℝ)^η := Real.one_le_rpow (by exact_mod_cast hx) he
  have h₂ : 1 ≤ T^2 := one_le_pow₀ ht
  rw [Real.rpow_add (by linarith : 0 < N),Real.rpow_one,mul_add (regular ..),mul_one]
  rw [← mul_assoc,mul_add]
  apply add_le_add
  · unfold regular
    apply le_trans (b:=32*K*1*T^2)
    · exact le_of_eq (by ring)
    gcongr
  · apply le_trans (b:=2*K*((s.sup id:ℕ)*(X:ℝ)^η/q))
    · gcongr
    apply le_trans (b:=2*K*(X:ℝ)^η*1*(((s.sup id:ℕ):ℝ)/q))
    · exact le_of_eq (by ring)
    unfold regular
    gcongr
    norm_num

end Spec

end Estimate
end MX19
