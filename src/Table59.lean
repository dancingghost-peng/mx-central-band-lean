import Cost59
import Powers59
import Error59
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
def reference (Q K J : ℝ) := Q*K*J^2

theorem normalize (h : 1 ≤ (H:ℝ)) (r : Range59 f z)
    (hk : 0 < K) (hq : 0 < Q) (he : Q*K=(H:ℝ)^(1+f-z)) :
    let T := (H:ℝ)^eps
    let J := (H:ℝ)^z
    T*J^2 * mainRate H eps T J K Q (T*(H:ℝ)^f) ≤
      72*constant59*(H:ℝ)^(-save)*reference Q K J := by
  intro T J
  have hp := zero_lt_one.trans_le h
  have hc := c_nn
  have hj : 0 < J := by unfold J; positivity
  have ht : 0 < T := by unfold T; positivity
  let u := (H:ℝ)^f
  have hu : 0 < u := by unfold u; positivity
  have hm := U_room (z:=z) h (mul_pos ht hu) (le_refl (T*u))
  have ha := exp59 h r
  change T^11*(H:ℝ)^(7/64:ℝ)*J*(u+Real.sqrt u*J^(7/64:ℝ)) ≤
    2*(H:ℝ)^(-save)*Real.sqrt ((H:ℝ)^(1+f-z)) at ha
  rw [←he] at ha
  let V := 36*constant59*J^2*Real.sqrt (Q*K)
  have hv : 0 ≤ V := by unfold V;positivity
  calc
    _ = V*(T^10*(H:ℝ)^(7/64:ℝ)*J)*(T*u+Real.sqrt (T*u)*J^(7/64:ℝ)) := by
      unfold V mainRate T u;ring
    _ ≤ V*(T^10*(H:ℝ)^(7/64:ℝ)*J)*(T*(u+Real.sqrt u*J^(7/64:ℝ))) :=
      mul_le_mul_of_nonneg_left hm (by positivity)
    _ = V*(T^11*(H:ℝ)^(7/64:ℝ)*J*(u+Real.sqrt u*J^(7/64:ℝ))) := by ring
    _ ≤ V*(2*(H:ℝ)^(-save)*Real.sqrt (Q*K)) := mul_le_mul_of_nonneg_left ha hv
    _ = _ := by
      unfold V reference
      have e := Real.sq_sqrt (show 0 ≤ Q*K by positivity)
      linear_combination 72*constant59*J^2*(H:ℝ)^(-save)*e

structure Grid (H : ℕ) (Q K f z : ℝ) where
  I : Finset ℕ
  d : ℕ → Block H eps
  w : ℕ → ℂ
  g : ℕ → ℝ
  hp : 0 < Q
  hk : 0 < K
  axis : Q*K=(H:ℝ)^(1+f-z)
  room : Range59 f z
  count : (I.card:ℝ) ≤ (H:ℝ)^eps*((H:ℝ)^z)^2
  coeff : ∀ i ∈ I, ‖w i‖ ≤ 1
  small : ∀ i ∈ I, ((d i).r.U:ℝ) ≤ (H:ℝ)^eps*(H:ℝ)^f
  lengths : ∀ i ∈ I, Bounds (d i) ((H:ℝ)^eps) ((H:ℝ)^z) K Q (g i)

def Grid.total (g : Grid H Q K f z) := ∑ i ∈ g.I, g.w i*(g.d i).value

theorem table59 :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ H : ℕ in atTop, ∀ {Q K f z : ℝ} (g : Grid H Q K f z),
      ‖g.total‖ ≤ C*(H:ℝ)^(-save)*reference Q K ((H:ℝ)^z) := by
  obtain ⟨C,hc,ha⟩ := block_bound (by unfold eps;norm_num : 0 < eps)
  have hm := c_nn
  refine ⟨C*72*constant59,by positivity,?_⟩
  filter_upwards [ha,eventually_ge_atTop (1:ℕ)] with H h hH
  intro Q K f z g
  have hh : 1 ≤ (H:ℝ) := by exact_mod_cast hH
  have hp := zero_lt_one.trans_le hh
  have hk := g.hk
  have hq := g.hp
  let R := mainRate H eps ((H:ℝ)^eps) ((H:ℝ)^z) K Q ((H:ℝ)^eps*(H:ℝ)^f)
  have hr : 0 ≤ R := by unfold R mainRate; positivity
  have hb (i : ℕ) (hi : i ∈ g.I) : ‖g.w i*(g.d i).value‖ ≤ C*R := by
    rw [norm_mul]
    apply (mul_le_of_le_one_left (norm_nonneg _) (g.coeff _ hi)).trans
    apply (h _).trans
    apply mul_le_mul_of_nonneg_left _ hc
    apply (price59 hH (g.lengths i hi)).trans
    have := g.small i hi
    unfold R mainRate
    gcongr
  unfold Grid.total
  apply (norm_sum_le ..).trans
  apply (sum_le_sum hb).trans
  rw [sum_const,nsmul_eq_mul,mul_left_comm]
  apply (mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_right g.count hr).trans (normalize hh g.room hk hq g.axis)) hc).trans
  exact le_of_eq (by ring)

end MX59
