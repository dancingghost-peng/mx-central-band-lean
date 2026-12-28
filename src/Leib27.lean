import Iter27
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
open Set

def normD (p : Test) (i : ℕ) := ∫ x : ℝ, ‖iteratedDeriv i p.f x‖
theorem nd_nn (p : Test) (i : ℕ) : 0 ≤ normD p i := integral_nonneg fun _ => norm_nonneg _
theorem wd (a b : ℂ) (i : ℕ) (x : ℝ) :
    ‖iteratedDeriv i (weight a b) x‖ = ‖b‖^i * ‖weight a b x‖ := by
  have he (n : ℕ) : iteratedDeriv n (weight a b) = weight (a*b^n) b := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [iteratedDeriv_succ,ih]
      funext z
      have h := (((hasDerivAt_id' z).ofReal_comp.const_mul b).cexp.const_mul (a*b^n)).deriv
      unfold weight
      rw [h,Complex.ofReal_one,pow_succ]
      ring
  rw [he]
  simp only [weight,norm_mul,norm_pow]
  ring

def dev (p : Test) (B C : ℝ) (i : ℕ) (x : ℝ) :=
  ∑ h ∈ range (i+1), B*((i.choose h:ℝ)*C^(i-h)*‖iteratedDeriv h p.f x‖)
variable {p : Test} {a b : ℂ} {B C : ℝ}
theorem product_point (hb : ‖b‖ ≤ C) (ha : ∀ x ∈ tsupport p.f, ‖weight a b x‖ ≤ B)
    (i : ℕ) (x : ℝ) :
    ‖iteratedDeriv i (p.f * weight a b) x‖ ≤ dev p B C i x := by
  rw [iteratedDeriv_mul (p.sm.contDiffAt.of_le (by exact WithTop.coe_le_coe.mpr le_top))
    ((weight_sm a b).contDiffAt.of_le (by exact WithTop.coe_le_coe.mpr le_top))]
  apply (norm_sum_le ..).trans
  apply sum_le_sum
  intro h _
  rw [norm_mul,norm_mul,Complex.norm_natCast,wd]
  by_cases hx : x ∈ tsupport p.f
  · have hB := (norm_nonneg _).trans (ha _ hx)
    have hC := (norm_nonneg _).trans hb
    apply le_trans (b:=(i.choose h:ℝ)*‖iteratedDeriv h p.f x‖ * (C^(i-h)*B))
    · gcongr; exact ha _ hx
    · exact le_of_eq (by ring)
  · have he := image_eq_zero_of_notMem_tsupport (f:=iteratedDeriv h p.f)
      (fun e => hx (dsupp p h e))
    simp [he]

theorem dev_int (p : Test) (B C : ℝ) (i : ℕ) : Integrable (dev p B C i) :=
  integrable_finsetSum _ fun h _ => ((di p h).const_mul _).const_mul _

theorem dev_eval (p : Test) (B C : ℝ) (i : ℕ) :
    (∫ x, dev p B C i x) = B*∑ h ∈ range (i+1), (i.choose h:ℝ)*C^(i-h)*normD p h := by
  unfold dev
  rw [integral_finsetSum _ (fun h _ => ((di p h).const_mul _).const_mul _),mul_sum]
  apply sum_congr rfl
  intro i _
  rw [integral_const_mul,integral_const_mul,normD]

theorem product_cost (u : Test) (eq : u.f = p.f * weight a b)
    (hb : ‖b‖ ≤ C) (ha : ∀ x ∈ tsupport p.f, ‖weight a b x‖ ≤ B) (i : ℕ) :
    normD u i ≤ B*∑ h ∈ range (i+1), (i.choose h:ℝ)*C^(i-h)*normD p h := by
  rw [← dev_eval]
  exact integral_mono (di u i) (dev_int p B C i) (fun x => by
    rw [eq];exact product_point hb ha i x)

end Spec

end Estimate
end MX19
