import Swap92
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


def r (p : Probe n) := coord37 p.f Complex.re
def i (p : Probe n) := coord37 p.f Complex.im
def cross (p q : Probe n) (z : ℍ) := complex (laplace37 (fun x => r p x*r q x)) z +
  complex (laplace37 (fun x => i p x*i q x)) z +
  Complex.I*(complex (laplace37 (fun x => r p x*i q x)) z -
    complex (laplace37 (fun x => i p x*r q x)) z)

theorem cross_i (sf : Squarefree n) (p q : Probe n) :
    Integrable (cross p q) (area43 n) ∧ (∫ z in region33 n, cross p q z) = 0 := by
  have a := (rr p).mul (rr q)
  have b := (ii p).mul (ii q)
  have c := (rr p).mul (ii q)
  have d := (ii p).mul (rr q)
  have y := ib sf a.lp
  have w := ib sf b.lp
  have j := ib sf c.lp
  have t := ib sf d.lp
  refine ⟨(y.add w).add ((j.sub t).const_mul Complex.I),?_⟩
  unfold cross r i
  erw [integral_add (y.add w) ((j.sub t).const_mul Complex.I)]
  simp only [Pi.add_apply,Pi.sub_apply]
  erw [integral_add y w,integral_const_mul,integral_sub j t]
  rw [trace_zero sf a,trace_zero sf b,trace_zero sf c,trace_zero sf d]
  ring

theorem formula (p q : Probe n) (z : ℍ) :
    2*(q.f z * star (p.f z) + grad 1 q.f z * star (grad 1 p.f z) +
       grad Complex.I q.f z * star (grad Complex.I p.f z)) =
    q.f z * star (p.shifted z) + q.shifted z * star (p.f z) - cross p q z := by
  have t (v : Probe n) (P : ℂ → ℝ) : coord37 v.f P z = P (v.f z) := coord37val _ _ _
  unfold cross r i complex
  rw [product (rr p).sm (rr q).sm,product (ii p).sm (ii q).sm,
    product (rr p).sm (ii q).sm,product (ii p).sm (rr q).sm]
  apply Complex.ext <;> simp [pair,grad,lap,Probe.shifted,Complex.star_def,t] <;> ring

theorem parts (sf : Squarefree n) : Parts n := by
  intro p q
  obtain ⟨c,z⟩ := cross_i sf p q
  have eq : 2*⟪p.graph,q.graph⟫ =
      ⟪p.rhs,q.value⟫ + ⟪p.value,q.rhs⟫ - ∫ z in region33 n, cross p q z := by
    have u := q.val2.integrable_mul p.val2.star
    have v := q.dx2.integrable_mul p.dx2.star
    have w := q.dy2.integrable_mul p.dy2.star
    have a := q.val2.integrable_mul (p.val2.add p.lap2).star
    have b := (q.val2.add q.lap2).integrable_mul p.val2.star
    have term {f g : ℍ → ℂ} (X Y : H n) (e : (X : ℍ → ℂ) =ᵐ[area43 n] f)
        (t : (Y : ℍ → ℂ) =ᵐ[area43 n] g) :
        ⟪X,Y⟫ = ∫ z in region33 n, (g * star f) z := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [e,t] with y hy hw
      rw [hy,hw];rfl
    rw [PiLp.inner_apply,Fin.sum_univ_three]
    change 2*(⟪p.value,q.value⟫ + ⟪p.dx2.toLp _,q.dx2.toLp _⟫ +
      ⟪p.dy2.toLp _,q.dy2.toLp _⟫) = _
    rw [term p.value q.value p.val2.coeFn_toLp q.val2.coeFn_toLp,
      term _ _ p.dx2.coeFn_toLp q.dx2.coeFn_toLp,term _ _ p.dy2.coeFn_toLp q.dy2.coeFn_toLp,
      term p.rhs q.value p.rhs_ae q.val2.coeFn_toLp,term p.value q.rhs p.val2.coeFn_toLp q.rhs_ae]
    erw [←integral_add u v,←integral_add (u.add v) w,←integral_const_mul,←integral_add a b,
      ←integral_sub (a.add b) c]
    exact integral_congr_ae (Eventually.of_forall (formula p q))
  rw [z,sub_zero,←swap sf p q,←two_mul] at eq
  exact mul_left_cancel₀ (by norm_num : (2:ℂ) ≠ 0) eq
end MX92
