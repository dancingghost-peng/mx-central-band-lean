import Point91
import Ambient91
open MeasureTheory Filter Set Real
open scoped Topology UpperHalfPlane ENNReal ContDiff MatrixGroups ComplexInnerProductSpace Classical
noncomputable section
namespace MX91
open MX MX18 MX19 MX19.Estimate MX19.Estimate.Spec CongruenceSubgroup
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
variable {n : ℕ} {sf : Squarefree n}

def mixed (f g : ℍ → ℂ) (x : ℍ × ℍ) : ℂ :=
  (kernel x.1 x.2:ℂ) * f x.1 * star (g x.2)

theorem finite (sf : Squarefree n) : IsFiniteMeasure (area43 n) :=
  ⟨by rw [area43,Measure.restrict_apply_univ];exact volumeLevel38 sf⟩

theorem kmass (sf : Squarefree n) (p : Point) :
    Integrable (fun x : ℍ × ℍ => kernel x.1 x.2) ((area43 n).prod volume) := by
  let := finite sf
  apply (integrable_prod_iff (profile_meas.comp
    (measurable_fst.dist measurable_snd)).aestronglyMeasurable).mpr
  refine ⟨Eventually.of_forall (mass_int p),?_⟩
  change Integrable (fun x : ℍ => ∫ w, ‖kernel x w‖) (area43 n)
  simp_rw [Real.norm_eq_abs,abs_of_nonneg (kn _ _),mass p]
  exact integrable_const 1

theorem symm (sf : Squarefree n) (p : Point) {f g : ℍ → ℂ}
    (c : Continuous f) (h : Continuous g) (a : Autom33 n false 0 f) (b : Autom33 n false 0 g)
    (v : ∃ A, ∀ z, ‖f z‖ ≤ A) (w : ∃ B, ∀ z, ‖g z‖ ≤ B) :
    (∫ z in region33 n, f z * star (conv profile g z)) =
     ∫ z in region33 n, conv profile f z * star (g z) := by
  obtain ⟨A,l⟩ := v
  obtain ⟨B,r⟩ := w
  have m : Measurable (mixed f g) := by
    have mk : Measurable (fun x : ℍ × ℍ => kernel x.1 x.2) :=
      profile_meas.comp (measurable_fst.dist measurable_snd)
    exact ((Complex.measurable_ofReal.comp mk).mul (c.measurable.comp measurable_fst)).mul
      (h.comp continuous_snd).star.measurable
  have t : IntegrableOn (mixed f g) (region33 n ×ˢ (Set.univ : Set ℍ)) planeSq36 := by
    rw [IntegrableOn,planeSq36,←Measure.prod_restrict,Measure.restrict_univ]
    apply (((kmass sf p).mul_const A).mul_const B).mono' m.aestronglyMeasurable
    refine Eventually.of_forall fun x => ?_
    rw [mixed,norm_mul,norm_star,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (kn _ _)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (l _) (kn _ _)) (r _) (norm_nonneg _)
      (mul_nonneg (kn _ _) ((norm_nonneg _).trans (l x.1)))
  have st (u : eff33 n) (x : ℍ × ℍ) : mixed f g (u • x) = mixed f g x := by
    change (profile (dist (u • x.1) (u • x.2)) : ℂ)*f (u • x.1)*star (g (u • x.2)) = _
    rw [dd36,(stable36 a).eff,(stable36 b).eff];rfl
  have e := (fdLeft36 sf).setIntegral_eq (fdRight36 sf) st
  have d := ((fdLeft36 sf).integrableOn_iff (fdRight36 sf) st).mp t
  rw [setIntegral_prod _ t] at e
  rw [IntegrableOn,planeSq36,←Measure.prod_restrict,Measure.restrict_univ] at d
  rw [planeSq36,←Measure.prod_restrict,Measure.restrict_univ,integral_prod_symm _ d] at e
  have row (z : ℍ) : (∫ w : ℍ, mixed f g (z,w)) = f z * star (conv profile g z) := by
    unfold conv
    change _ = f z * (starRingEnd ℂ) _
    rw [←integral_conj,←integral_const_mul]
    apply integral_congr_ae
    refine Eventually.of_forall fun u => ?_
    simp [mixed,kernel]
    ring
  have col (w : ℍ) : (∫ z : ℍ, mixed f g (z,w)) = conv profile f w * star (g w) := by
    simp [mixed,conv,kernel,dist_comm w,integral_mul_const]
  simp only [row,col] at e
  exact e

theorem identify (sf : Squarefree n) (p : Point) (d : Local n)
    (x y : H n) {f : ℍ → ℂ} (a : Autom33 n false 0 f)
    (c : Continuous f) (b : ∃ M, ∀ z, ‖f z‖ ≤ M)
    (e : (x : ℍ → ℂ) =ᵐ[area43 n] f)
    (v : (y : ℍ → ℂ) =ᵐ[area43 n] conv profile f) :
    y = resolvent43 (J n) x := by
  apply resolve d
  intro q
  obtain ⟨C,h⟩ := q.bound
  have s := symm (g:=q.shifted) sf p c (q.cont.add q.lcont) a q.stable b
    ⟨C,fun z => (norm_add_le _ _).trans (h z)⟩
  simp_rw [probe_eq p] at s
  rw [L2.inner_def,L2.inner_def]
  refine Eq.trans ?_ (s.symm.trans ?_)
  · apply integral_congr_ae
    filter_upwards [q.rhs_ae,v] with z hz hw
    rw [hz,hw];rfl
  apply integral_congr_ae
  filter_upwards [q.val2.coeFn_toLp,e] with z hz hw
  unfold Probe.value
  rw [hz,hw];rfl
end MX91
