import Limit92
import Fixed92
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

variable {l : ℝ} {a p : ℍ → ℝ}

theorem pass (v : Lifted n a) (b : Bump) (C : ℝ)
    (m : ∀ j : ℕ, ∀ w, act b (act (bump j) a) w = C * act (bump j) a w)
    (c : Continuous p) (k : HasCompactSupport p) :
    (∫ z, p z * act b a z) = C * ∫ z, p z * a z := by
  rw [act_symm b v.localInt v.meas c k]
  apply tendsto_nhds_unique (weakLimit v (act_cont b c.locallyIntegrable) (act_compact b k))
  apply ((weakLimit v c k).const_mul C).congr
  intro j
  have u := act_cont (bump j) v.localInt
  simp only [avg,←mul_div_assoc,integral_div]
  rw [←act_symm b u.locallyIntegrable u.measurable c k,←integral_const_mul]
  apply congrArg (· / massB (bump j))
  apply integral_congr_ae
  filter_upwards with z
  rw [m];ring

theorem recover (v : Lifted n a) (t : PlaneWeak a l) :
    ∃ f : ℂ → ℝ, PDE37 l f ∧ Sm f ∧ Orb n (onH37 f) ∧ a =ᵐ[volume] onH37 f := by
  by_cases u : ∃ (j : ℕ) (z : ℍ), S (bump j) a z ≠ 0
  · obtain ⟨j,z,e⟩ := u
    obtain ⟨b,C,d,h⟩ := fixed (classical (bump j) v.localInt t) e
    have m (i : ℕ) (w : ℍ) : act b (act (bump i) a) w = C * act (bump i) a w :=
      h _ (classical _ v.localInt t) w
    refine ⟨C⁻¹ • S b a,scale_pde (classical _ v.localInt t) _,
      fun _ hx => contDiffAt_const.smul (S_smooth b v.localInt _ hx),?_,?_⟩
    · intro g w
      exact congrArg (fun x : ℝ => C⁻¹ • x) (S_orb b v.orb g w)
    · change a =ᵐ[volume] (fun w => C⁻¹ * act b a w)
      apply determined v.localInt (continuous_const.mul (act_cont b v.localInt)).locallyIntegrable
      intro p c k
      have eq (z : ℍ) : p z * (C⁻¹ * act b a z) = C⁻¹ * (p z * act b a z) := mul_left_comm _ _ _
      calc
        _ = C⁻¹ * (∫ z, p z * act b a z) := by rw [pass v b C m c k,inv_mul_cancel_left₀ d]
        _ = ∫ z, p z * (C⁻¹ * act b a z) := by
          rw [←integral_const_mul]
          exact integral_congr_ae (Eventually.of_forall fun z => (eq z).symm)
  · push Not at u
    refine ⟨fun _ => 0,pde0 _,fun _ _ => contDiffAt_const,fun _ _ => rfl,?_⟩
    apply detect v.localInt
    intro f c k
    apply tendsto_nhds_unique (weakLimit v c.cont k)
    have e (i : ℕ) (w : ℍ) : avg i a w = 0 := by
      change S (bump i) a w / massB (bump i) = 0
      rw [u,zero_div]
    simp [e]
end MX92
