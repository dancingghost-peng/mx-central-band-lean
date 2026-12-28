import Interval93
import Mean93
import Budget93
import Extension93
open MeasureTheory Filter Set Real
open scoped Topology UpperHalfPlane ENNReal ContDiff MatrixGroups ComplexInnerProductSpace Classical
noncomputable section
namespace MX93
open MX91 ModularGroup
open scoped Modular Pointwise
open MX MX18 MX19 MX19.Estimate MX19.Estimate.Spec CongruenceSubgroup
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
variable {n : ℕ} {sf : Squarefree n}

variable {f : ℍ → ℂ} {x : H n} {C : ℝ}

theorem sqmem (x : H n) {f : ℍ → ℂ} (e : (x : ℍ → ℂ) =ᵐ[area43 n] f) :
    Integrable (fun z => ‖f z‖^2) (area43 n) :=
  (memLp_two_iff_integrable_sq_norm ((Lp.memLp _).ae_eq e).aestronglyMeasurable).mp
    ((Lp.memLp _).ae_eq e)
theorem avg_pay (sf : Squarefree n) (b : Budget n C) (h : BC n f)
    (e : (x : ℍ → ℂ) =ᵐ[area43 n] f) :
    MemLp (avg n f) 2 (area43 n) ∧
      (∫ z, ‖avg n f z‖^2 ∂area43 n) ≤ C * ‖x‖^2 := by
  let F (z : ℍ) := ‖f z‖^2
  have s : MX92.Orb n F := fun g z => by unfold F;rw [(stable36 h.aut).eff]
  obtain ⟨i,t⟩ := b F s (h.cont.norm.pow 2) (fun _ => sq_nonneg _) (sqmem _ e)
  have v (z : ℍ) : ‖avg n f z‖^2 ≤ run n F z := by
    by_cases u : good z
    · have p : 1 ≤ (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero sf.ne_zero
      have a := sq_avg (walk_c h.cont z) p
      simpa [intervalIntegral.integral_of_le (by linarith : 0 ≤ (n:ℝ)),avg,run,moved,u,F,walk] using a
    rw [avg,if_neg u,norm_zero,zero_pow (by decide : 2≠0)]
    exact run_pos n (fun _ => sq_nonneg _) z
  have m := avg_meas n h.cont
  have k : Integrable (fun z => ‖avg n f z‖^2) (area43 n) := by
    apply i.mono' (m.norm.pow_const 2).aestronglyMeasurable
    filter_upwards with z
    rw [Real.norm_of_nonneg (sq_nonneg _)];exact v z
  refine ⟨(memLp_two_iff_integrable_sq_norm m.aestronglyMeasurable).mpr k,?_⟩
  exact ((integral_mono k i v).trans t).trans_eq (congrArg (C*·) (error43 e))

theorem mean_map (sf : Squarefree n) (p : 0≤C) (b : Budget n C) :
    ∃ M : H n →L[ℂ] H n, ∀ f : ℍ → ℂ, BC n f → ∀ x : H n, (x : ℍ → ℂ) =ᵐ[area43 n] f →
      (M x : ℍ → ℂ) =ᵐ[area43 n] avg n f := by
  let R (u v : H n) := ∃ f, BC n f ∧ (u : ℍ → ℂ) =ᵐ[area43 n] f ∧
    (v : ℍ → ℂ) =ᵐ[area43 n] avg n f
  have i : ∃ M : H n →L[ℂ] H n, (∀ x, ‖M x‖ ≤ √C*‖x‖) ∧ ∀ x v, R x v → M x = v := by
    apply by_relation R _ _ _ (Real.sqrt_nonneg C)
    · rintro x y ⟨f,h,e,u⟩
      apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow,Real.sq_sqrt p,←error43 u]
      exact (avg_pay sf b h e).2
    · refine ⟨_,BC.zero,Lp.coeFn_zero _ _ _,?_⟩
      rw [avg_zero];exact Lp.coeFn_zero _ _ _
    · rintro x y v w ⟨f,h,e,u⟩ ⟨g,j,d,l⟩
      refine ⟨_,h.plus j,(Lp.coeFn_add _ _).trans (e.add d),?_⟩
      rw [avg_add _ h.cont j.cont]
      exact (Lp.coeFn_add _ _).trans (u.add l)
    · rintro c x v ⟨f,h,e,u⟩
      refine ⟨_,h.scale c,(Lp.coeFn_smul _ _).trans ?_,(Lp.coeFn_smul _ _).trans ?_⟩
      · filter_upwards [e] with z hz; simp only [Pi.smul_apply,hz]
      rw [avg_smul]
      filter_upwards [u] with z hz; simp only [Pi.smul_apply,hz]
  obtain ⟨M,_,h⟩ := i
  refine ⟨M,fun f v x e => ?_⟩
  have m := (avg_pay sf b v e).1
  rw [h x (m.toLp _) ⟨_,v,e,m.coeFn_toLp⟩]
  exact m.coeFn_toLp
end MX93
