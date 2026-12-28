import Local92
import Smooth92
open MeasureTheory Filter Set Real
open scoped Topology UpperHalfPlane ENNReal ContDiff MatrixGroups ComplexInnerProductSpace Classical
noncomputable section
namespace MX92
open MX91
open MX MX18 MX19 MX19.Estimate MX19.Estimate.Spec CongruenceSubgroup
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
variable {n : ℕ} {sf : Squarefree n}

variable {f p : ℂ → ℝ} {a b : ℍ → ℝ}
open UpperHalfPlane

theorem sm_move (h : Sm f) (g : eff33 n) :
    Sm (wrap (fun z => f (g • z : ℍ))) := by
  obtain ⟨a,_,t⟩ := repr33 g
  intro x hx
  let z : ℍ := ⟨x,hx⟩
  let B := Matrix.SpecialLinearGroup.mapGL ℝ a
  let A (w : ℂ) := num B w / denom B w
  have e (w : ℍ) : A w = ((g • w : ℍ) : ℂ) := by
    rw [t,coe_specialLinearGroup_apply]
    rfl
  have d : ContDiffAt ℝ ∞ A x := by
    have q : denom B x ≠ 0 := denom_ne_zero B z
    have m : ContDiffAt ℂ ∞ (num B) x := by unfold num; fun_prop
    have r : ContDiffAt ℂ ∞ (denom B) x := by unfold denom; fun_prop
    exact (m.div r q).restrict_scalars ℝ
  have j : H37 (A x) := by
    change H37 (A z)
    rw [e]
    exact im_pos _
  apply ((h _ j).comp x d).congr_of_eventuallyEq
  filter_upwards [hnhds hx] with w hw
  rw [wrap,dif_pos (show 0<w.im from hw),Function.comp_apply,show A w = _ from e ⟨w,hw⟩]

theorem moveM (a : ℍ → ℝ) (g : eff33 n) (z : ℍ) (s : ℝ) (k : ℕ) :
    M37 k (fun w => a (g • w)) z s = M37 k a (g • z) s := by
  have j : MeasurableEmbedding (fun w : ℍ => g • w) := by
    obtain ⟨q,_,t⟩ := repr33 g
    rw [funext t]
    exact emb33 q
  rw [M37,M37,←(mp_eff33 g).integral_comp j (K37 k a (g • z) s)]
  simp [K37,u37,dd36]

theorem M3_inj (x : Continuous a) (y : Continuous b) (z : ℍ)
    (v : ∀ s, 0<s → M37 3 a z s = M37 3 b z s) : a z = b z := by
  have m (s : ℝ) (e : 0<s) : M37 2 a z s = M37 2 b z s := by
    have h := zeroDer37 e ((mThree37 x z e).sub (mThree37 y z e))
      (fun _ t => sub_eq_zero.mpr (v _ t))
    linarith
  have l (s : ℝ) (e : 0<s) : M37 1 a z s = M37 1 b z s := by
    have h := zeroDer37 e ((mTwo37 x z e).sub (mTwo37 y z e))
      (fun _ t => sub_eq_zero.mpr (m _ t))
    linarith
  have j (s : ℝ) (e : 0<s) : B37 a z s = B37 b z s :=
    sub_eq_zero.mp (zeroDer37 e ((mOne37 x z e).sub (mOne37 y z e))
      (fun _ t => sub_eq_zero.mpr (l _ t)))
  apply mul_left_cancel₀ (show 2*π ≠ 0 by positivity)
  exact tendsto_nhds_unique (center37 x z) ((center37 y z).congr' (by
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [j _ hs]))

theorem eff_cont (g : eff33 n) : Continuous (fun w : ℍ => g • w) := by
  obtain ⟨q,_,t⟩ := repr33 g
  rw [funext t]
  exact (gIso36 q).continuous

theorem natural (h : Sm f) (d : Sm p) (g : eff33 n)
    (v : ∀ w : ℍ, p w = f (g • w : ℍ)) (z : ℍ) :
    laplace37 p z = laplace37 f (g • z : ℍ) := by
  refine M3_inj d.lp.cont (h.lp.cont.comp (eff_cont g)) z ?_
  intro s e
  have i := d.mm z s e
  rw [show onH37 p = fun w => onH37 f (g • w : ℍ) from funext v,moveM,moveM,moveM] at i
  change _ = M37 3 (fun w => onH37 (laplace37 f) (g • w)) z s
  rw [moveM]
  linarith [h.mm (g • z) s e]
end MX92
