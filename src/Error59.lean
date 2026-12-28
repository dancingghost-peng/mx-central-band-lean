import Truncate59
open Finset Filter
noncomputable section
namespace MX59
open MX MX18 MX19 MX19.Estimate MX19.Estimate.Spec MX58
open scoped FourierTransform ContDiff Classical SchwartzMap
open Real MeasureTheory FourierTransform
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 18000

variable {H m : ℕ}

theorem row_tail (hm : 100000000000 ≤ m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {H : ℕ}, 1 ≤ (H:ℝ) → ∀ v : Row H,
      Summable v.dual ∧ ‖v.error‖ ≤ C / (H:ℝ)^86 := by
  obtain ⟨C,hc,h⟩ := tail m
  refine ⟨C,hc,?_⟩
  intro H hh v
  have hp := zero_lt_one.trans_le hh
  have he := h v.p v.σ v.u (-v.A*v.D*Nat.gcdA v.B (v.k*v.P))
    v.hy v.hk v.hp v.sm v.low v.high v.pos v.J v.cut
  refine ⟨he.1,?_⟩
  unfold Row.error Row.uncut
  rw [equation3 v.hk v.hp v.hr v.hb v.hu (v.p.test v.y) v.hy v.σ v.S v.out v.F v.samples]
  apply he.2.trans
  have hl := zero_lt_one.trans_le v.sm.hl
  have hr := v.pos
  have hv := v.hy
  have hk := v.hk
  have ht := v.hp
  have hg : v.L ≤ H := v.speed.trans (by simpa using Real.rpow_le_rpow_of_exponent_le hh (by norm_num : (1/1000000000:ℝ) ≤ 1))
  have hu := ratio_power hh (by positivity : 0 < ((v.k*v.P:ℕ):ℝ)/v.Y) hl v.pos v.speed v.cutoff m hm
  have hw := v.period
  have hy := v.height
  apply le_trans (b:= C*((H:ℝ)^5)^2*H^2*(1/(H:ℝ)^100)*H^2)
  · gcongr
  exact le_of_eq (by field_simp)

theorem table_tail :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {H : ℕ}, 1 ≤ (H:ℝ) → ∀ (I : Finset ℕ)
      (rows : ℕ → Row H) (weight : ℕ → ℂ),
      (I.card:ℝ) ≤ (H:ℝ)^50 → (∀ i ∈ I, ‖weight i‖ ≤ (H:ℝ)^4) →
      ‖∑ i ∈ I, weight i*(rows i).error‖ ≤ C / (H:ℝ)^32 := by
  obtain ⟨C,hc,h⟩ := row_tail (le_refl 100000000000)
  refine ⟨C,hc,?_⟩
  intro H hh I rows weight hI hw
  have hp := zero_lt_one.trans_le hh
  apply (norm_sum_le ..).trans
  apply (sum_le_sum (s:=I) (g:=fun _ => (H:ℝ)^4*(C/(H:ℝ)^86)) ?_).trans
  · rw [sum_const,nsmul_eq_mul]
    apply (mul_le_mul_of_nonneg_right hI (by positivity : 0 ≤ (H:ℝ)^4*(C/(H:ℝ)^86))).trans
    exact le_of_eq (by field_simp)
  intro i hi
  rw [norm_mul]
  exact mul_le_mul (hw i hi) (h hh (rows i)).2 (norm_nonneg _) (by positivity)

end MX59
