import Special24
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

open scoped SchwartzMap
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set E}
def Jets (K : Set E) (f : ℝ → E → ℂ) : Prop :=
  (∀ L, ContDiff ℝ ∞ (f L)) ∧
  ∀ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℝ, 1 ≤ L → ∀ x ∈ K,
    ‖iteratedFDeriv ℝ n (f L) x‖ ≤ C*L^n

theorem all_degrees (P : ℕ → ℝ → Prop)
    (mono : ∀ n a b, a ≤ b → P n a → P n b) (h : ∀ n, ∃ a, P n a) (m : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n ≤ m, P n C := by
  choose a ha using h
  let C := (range (m+1)).sup' (nonempty_range_iff.mpr (by omega)) a
  refine ⟨max 1 C,le_max_left ..,fun n hn => mono n (a n) _ ?_ (ha n)⟩
  exact (le_sup' a (mem_range.mpr (Nat.lt_succ_of_le hn))).trans (le_max_right ..)

theorem compact_derivs {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : E → F} (hk : IsCompact K) (hg : ContDiff ℝ ∞ g) (m : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n ≤ m, ∀ x ∈ K, ‖iteratedFDeriv ℝ n g x‖ ≤ C :=
  all_degrees (fun n C => ∀ x ∈ K, ‖iteratedFDeriv ℝ n g x‖ ≤ C)
    (fun _ _ _ h e x hx => (e x hx).trans h)
    (fun n => hk.exists_bound_of_continuousOn
      (hg.continuous_iteratedFDeriv (m:=n) (by exact WithTop.coe_le_coe.mpr le_top)).continuousOn) m

theorem Jets.fixed {g : E → ℂ} (hk : IsCompact K) (hg : ContDiff ℝ ∞ g) :
    Jets K (fun _ => g) := by
  refine ⟨fun _ => hg,fun n => ?_⟩
  obtain ⟨C,hc,h⟩ := compact_derivs hk hg n
  exact ⟨C,by linarith,fun L hl x hx => (h n le_rfl x hx).trans
    (le_mul_of_one_le_right (by linarith) (one_le_pow₀ hl))⟩

def BoundedLine (f : ℝ → ℂ) : Prop :=
  ContDiff ℝ ∞ f ∧ ∀ n : ℕ, ∃ B : ℝ, ∀ x, ‖iteratedFDeriv ℝ n f x‖ ≤ B

theorem schwartz_line (f : 𝓢(ℝ,ℂ)) : BoundedLine f :=
  ⟨f.smooth _,fun n => ⟨SchwartzMap.seminorm ℝ 0 n f,fun x => by
    simpa using SchwartzMap.le_seminorm ℝ 0 n f x⟩⟩

theorem Jets.osc {f : ℝ → ℂ} {p : E → ℝ} (hk : IsCompact K)
    (hp : ContDiff ℝ ∞ p) (hf : BoundedLine f) :
    Jets K (fun L x => f (L*p x)) := by
  refine ⟨fun _ => hf.1.comp (contDiff_const.mul hp),fun n => ?_⟩
  obtain ⟨C,hc,h⟩ := compact_derivs hk hp n
  obtain ⟨B,hb,g⟩ := all_degrees (fun i b => ∀ x, ‖iteratedFDeriv ℝ i f x‖ ≤ b)
    (fun _ _ _ e h x => (h x).trans e) hf.2 n
  refine ⟨n.factorial*B*C^n,by positivity,?_⟩
  intro L hl x hx
  rw [mul_assoc,← mul_pow]
  apply norm_iteratedFDeriv_comp_le hf.1 (contDiff_const.mul hp) (by exact WithTop.coe_le_coe.mpr le_top) x (fun i hi => g i hi _)
  intro i hi hi'
  change ‖iteratedFDeriv ℝ i (fun z => L • p z) x‖ ≤ _
  rw [iteratedFDeriv_const_smul_apply' (hp.of_le (by exact WithTop.coe_le_coe.mpr le_top)).contDiffAt,
    norm_smul,Real.norm_of_nonneg (by linarith : 0 ≤ L)]
  apply le_trans (b:=C*L)
  · rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (h i hi' x hx) (by linarith)
  simpa using pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le hc hl) hi
end Estimate
end MX19
