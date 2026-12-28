import Column59
open Finset Filter
noncomputable section
namespace MX59
open MX MX18 MX19 MX19.Estimate MX19.Estimate.Spec MX58
open scoped FourierTransform ContDiff Classical SchwartzMap
open Real MeasureTheory FourierTransform
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 18000

variable {H : ℕ} {Q K f z : ℝ}

/-- k is allowed to vary through any subset within a fixed column. -/
structure Columns (t : Rows H) (Q K f z : ℝ) where
  key : ℕ → ℕ
  data : ∀ i ∈ t.I.image key, Column t (t.I.filter (fun a => key a=i)) Q ((H:ℝ)^eps)
  count : ((t.I.image key).card:ℝ) ≤ ((H:ℝ)^eps)^3*((H:ℝ)^z)^2*((H:ℝ)^f)^2
  upper : f ≤ 12/100
  lower : (H:ℝ)^(26/100:ℝ) ≤ K

def Rows.full (t : Rows H) := ∑ i ∈ t.I, t.w i*(t.v i).uncut
def Rows.centerSum (t : Rows H) := ∑ i ∈ t.I, t.w i*(t.v i).dual 0

theorem zero_power (hh : 1 ≤ (H:ℝ)) (hf : f ≤ 12/100) (hk : (H:ℝ)^(26/100:ℝ) ≤ K) :
    ((H:ℝ)^eps)^5*((H:ℝ)^f)^2 ≤ (H:ℝ)^(-save)*K := by
  have hp := zero_lt_one.trans_le hh
  apply le_trans _ (mul_le_mul_of_nonneg_left hk (by positivity))
  rw [←Real.rpow_mul_natCast hp.le,←Real.rpow_mul_natCast hp.le,
    ←Real.rpow_add hp,←Real.rpow_add hp]
  apply Real.rpow_le_rpow_of_exponent_le hh
  unfold eps save
  push_cast
  linarith

theorem center59 :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {H : ℕ}, 1 ≤ (H:ℝ) → ∀ {Q K f z : ℝ}
      (t : Rows H), 0 < Q → Columns t Q K f z →
      ‖t.centerSum‖ ≤ C*(H:ℝ)^(-save)*reference Q K ((H:ℝ)^z) := by
  obtain ⟨C,hc,h⟩ := zero_entry
  refine ⟨10*C,by positivity,?_⟩
  intro H hh Q K f z t hq e
  unfold Rows.centerSum
  apply (norm_sum_le ..).trans
  rw [← sum_fiberwise_of_maps_to (s:=t.I) (t:=t.I.image e.key) (g:=e.key)
    (fun _ hi => mem_image_of_mem _ hi) (fun i => ‖t.w i*(t.v i).dual 0‖)]
  apply (sum_le_sum (fun i hi => zero_column hc (by positivity) hq.le h _ _ (e.data i hi))).trans
  rw [sum_const,nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_right e.count (by positivity)).trans
  apply le_trans _ ((mul_le_mul_of_nonneg_left (zero_power hh e.upper e.lower)
    (by positivity : 0 ≤ 10*C*Q*((H:ℝ)^z)^2)).trans _)
  · exact le_of_eq (by ring)
  · exact le_of_eq (by unfold reference;ring)

theorem full59 :
    ∃ C D : ℝ, 0 ≤ C ∧ 0 ≤ D ∧ ∀ᶠ H : ℕ in atTop, ∀ {Q K f z : ℝ}
      (g : Grid H Q K f z) (t : Rows H), Layout g t → Columns t Q K f z →
      ‖t.full‖ ≤ C*(H:ℝ)^(-save)*reference Q K ((H:ℝ)^z) + D/(H:ℝ)^32 := by
  obtain ⟨C,D,hc,hd,h⟩ := end59
  obtain ⟨B,hb,h'⟩ := center59
  refine ⟨C+B,D,by positivity,hd,?_⟩
  filter_upwards [h,eventually_ge_atTop (1:ℕ)] with H hh hH
  intro Q K f z g t l e
  have he : t.full = t.nonzero + t.centerSum := by
    rw [Rows.full,Rows.nonzero,Rows.centerSum,←sum_add_distrib]
    apply sum_congr rfl
    intros
    ring
  rw [he]
  apply (norm_add_le ..).trans
  apply (add_le_add (hh g t l) (h' (by exact_mod_cast hH : 1 ≤ (H:ℝ)) t g.hp e)).trans
  exact le_of_eq (by ring)

end MX59
