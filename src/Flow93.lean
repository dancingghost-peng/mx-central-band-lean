import Pay93
import Inverse93
import Atlas93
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

variable {C : ℝ}

theorem displace (sf : Squarefree n) (p : 0 ≤ C) (b : Budget n C) :
    ∃ D : Triple n →L[ℂ] H n, (∀ x, ‖D x‖ ≤ √(1+n*C)*‖x‖) ∧
    ∀ q : Probe n, (D q.graph : ℍ → ℂ) =ᵐ[area43 n] loss n q.f := by
  let R (x : Triple n) (y : H n) := ∃ f, Witness x f ∧ (y : ℍ → ℂ) =ᵐ[area43 n] loss n f
  have h : ∃ D : Triple n →L[ℂ] H n, (∀ x, ‖D x‖ ≤ √(1+n*C)*‖x‖) ∧
      ∀ x y, R x y → D x = y := by
    apply by_relation R _ _ _ (Real.sqrt_nonneg _)
    · rintro x y ⟨f,v,j⟩
      apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow,Real.sq_sqrt (by positivity),←error43 j]
      exact (loss_pay sf p b v).2
    · refine ⟨_,w_zero,(Lp.coeFn_zero _ _ _).trans ?_⟩
      filter_upwards with z
      simp [loss,avg_zero]
    · rintro x y v w ⟨f,u,i⟩ ⟨g,r,j⟩
      refine ⟨_,u.plus r,(Lp.coeFn_add v w).trans ?_⟩
      filter_upwards [i,j] with z hz hy
      simp only [Pi.add_apply,hz,hy,loss,avg_add n u.a.cont r.a.cont]
      ring
    · rintro c x v ⟨f,u,i⟩
      refine ⟨_,u.scale c,(scale_ae c i).trans ?_⟩
      filter_upwards with z
      simp only [Pi.smul_apply,loss,avg_smul,smul_eq_mul]
      ring
  obtain ⟨D,t,e⟩ := h
  refine ⟨D,t,fun q => ?_⟩
  have m := (loss_pay sf p b (witness q)).1
  rw [e q.graph (m.toLp _) ⟨_,witness q,m.coeFn_toLp⟩]
  exact m.coeFn_toLp

theorem cusp (sf : Squarefree n) : ∃ M, Nonempty (CuspFlow sf ht M) := by
  obtain ⟨C,p,b⟩ := budget sf
  obtain ⟨D,t,e⟩ := displace sf p b
  obtain ⟨U,r⟩ := mean_map sf p b
  refine ⟨√(1+n*C),⟨⟨by positivity,constantFlow D t 1,divide n,U,divide_mul,?_,?_⟩⟩⟩
  · intro s
    have a := atCusps38 s.property.1 s.property.2
    have m : BC n s.val := by
      refine ⟨a.auto,a.cont,?_⟩
      obtain ⟨K,h⟩ := bounded38 sf a.auto (fun g => (chart38 s.property.1 g).fall)
      exact ⟨K,h⟩
    have u := r _ m (embed43 sf false 0 s) (square43 sf s).coeFn_toLp
    rw [avg_cusp a] at u
    exact Lp.ext (u.trans (Lp.coeFn_zero _ _ _).symm)
  intro q
  refine ⟨_,line D t 1 q 0,?_⟩
  simp only [zero_smul,one_smul,zero_add,sub_zero]
  have u := r _ (bounded_probe q) q.value q.val2.coeFn_toLp
  apply Lp.ext
  filter_upwards [divide_mul (D q.graph),e q,u,q.val2.coeFn_toLp,
    Lp.coeFn_sub q.value (U q.value)] with z a i j k l
  apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (height_pos z).ne')
  change q.value z = _ at k
  rw [a,i,l,Pi.sub_apply,k,j]
  rfl

theorem charts (sf : Squarefree n) : Nonempty (MX91.Charts sf) := by
  obtain ⟨M,⟨t⟩⟩ := cusp sf
  exact ⟨⟨ht,ht_meas,atlas sf,M,t⟩⟩
end MX93
