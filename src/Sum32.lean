import Cap32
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

open scoped Topology
/- Summability of the actual ungrouped rows.  No estimate for a grouped trace is used. -/
namespace Modes31
variable {q : ℕ} {hol : Bool} (a : Modes31 q hol)

def cost32 (j : ℕ) : ℝ := (1/4:ℝ)^j / ((2:ℝ)^j)^2

theorem square32 {C : ℝ} (d : a.D47 C (allowance 1)) {n : ℕ} (hn : 0 < n) :
    Summable fun i => cost32 (a.height32 i) * ‖a.rho i n‖^2 := by
  obtain ⟨B,hB,h⟩ := a.column32 d hn
  have g := (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num)).mul_left B
  apply summable_of_sum_le (c:=∑' j : ℕ, B * (1/4:ℝ)^j) (fun i => by unfold cost32;positivity)
  intro s
  have hfin (j : ℕ) :
      ∑ i ∈ s, (if a.height32 i = j then cost32 j * ‖a.rho i n‖^2 else 0)
        ≤ B*(1/4:ℝ)^j := by
    rw [← sum_filter,← mul_sum]
    let t := s.filter (fun i => a.height32 i = j)
    have hsub : ∑ i ∈ t, ‖a.rho i n‖^2 ≤ ∑ i ∈ a.capSet (4*2^j), ‖a.rho i n‖^2 := by
      rw [← sum_subset (show t ∩ a.capSet (4*2^j) ⊆ t from Finset.inter_subset_left) (f:=fun i => ‖a.rho i n‖^2)
        (by
          intro i hi hout
          have he := (mem_filter.mp hi).2
          have hh : ¬ a.live i := fun e =>
            hout (Finset.mem_inter.mpr ⟨hi,he ▸ a.cap32 e⟩)
          simp [rho,hh])]
      exact sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right (fun _ _ _ => sq_nonneg _)
    apply (mul_le_mul_of_nonneg_left (hsub.trans (h j)) (by unfold cost32;positivity : 0 ≤ cost32 j)).trans
    exact le_of_eq (by unfold cost32;field_simp)
  let v := s.image a.height32
  apply le_trans _ (g.sum_le_tsum v (by intro j _;positivity))
  apply le_trans _ (sum_le_sum (s:=v) (fun j _ => hfin j))
  rw [sum_comm]
  apply le_of_eq
  apply sum_congr rfl
  intro i hi
  have hi' : a.height32 i ∈ v := Finset.mem_image_of_mem _ hi
  simp [hi']

theorem paired32 {C : ℝ} (d : a.D47 C (allowance 1)) {x y : ℕ} (hx : 0 < x) (hy : 0 < y)
    (h : ℕ → ℂ) {A : ℝ} (_ha : 0 ≤ A)
    (b : ∀ i, a.live i → ‖h i‖ * ((2:ℝ)^a.height32 i)^2 ≤ A*(1/4:ℝ)^a.height32 i) :
    Summable (fun i => ‖h i * (a.rho i x * star (a.rho i y))‖) := by
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ (((a.square32 d hx).add
    (a.square32 d hy)).mul_left A)
  intro i
  by_cases hl : a.live i
  · rw [norm_mul,norm_mul,norm_star,← mul_add,← mul_assoc A]
    have hb : ‖h i‖ ≤ A * cost32 (a.height32 i) := by
      rw [cost32,← mul_div_assoc,le_div_iff₀ (by positivity)];exact b i hl
    exact mul_le_mul hb (by nlinarith [sq_nonneg (‖a.rho i x‖-‖a.rho i y‖)])
      (by positivity) ((norm_nonneg _).trans hb)
  · simp [rho,hl]

end Modes31
/-- A conditional identity along finite truncations in the original coordinates.
Only convergence of one exhaustion is needed. -/
def Truncated32 {ι : Type} (f : ι → ℂ) (z : ℂ) : Prop :=
  ∃ S : ℕ → Finset ι, Tendsto S atTop atTop ∧
    Tendsto (fun k => ∑ i ∈ S k, f i) atTop (𝓝 z)

theorem restore32 {ι : Type} {f : ι → ℂ} {z : ℂ}
    (p : Truncated32 f z) (h : Summable fun i => ‖f i‖) : HasSum f z := by
  obtain ⟨S,t,g⟩ := p
  have l := (summable_norm_iff.mp h).hasSum
  have eq : ∑' i, f i = z := tendsto_nhds_unique (l.comp t) g
  exact eq ▸ l
end Spec

end Estimate
end MX19
