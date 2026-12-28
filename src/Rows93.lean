import Clip93
import Geometry93
import Quadratic93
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

open Metric

def diff (j : ℕ) (x y w : ℍ) := clip j (dist y w)-clip j (dist x w)
theorem diff_int (j : ℕ) (x y : ℍ) {L : Set ℍ} (h : IsCompact L) :
    IntegrableOn (fun w => diff j x y w ^2) L := by
  have m (v : ℍ) : Measurable (fun w => clip j (dist v w)) :=
    (allow j).1.comp (measurable_const.dist measurable_id)
  apply (integrableOn_const (C:=((j:ℝ)+j)^2) h.measure_lt_top.ne (μ:=volume)).mono'
    (((m y).sub (m x)).pow_const _).aestronglyMeasurable
  filter_upwards with w
  rw [Real.norm_of_nonneg (sq_nonneg _),←sq_abs]
  apply pow_le_pow_left₀ (abs_nonneg _)
  change |diff j x y w| ≤ (j:ℝ)+j
  rw [diff,abs_le]
  constructor <;> linarith [clip_le j (dist y w),clip_le j (dist x w),
    ((allow j).2 (dist y w)).1,((allow j).2 (dist x w)).1]

theorem row_lim (j : ℕ) (x : ℍ) {L : Set ℍ} (h : IsCompact L) :
    Tendsto (fun y => ∫ w in L, diff j x y w ^2) (𝓝 x) (𝓝 0) := by
  have q (s : ℝ) : ∀ᵐ w ∂volume.restrict L, dist x w ≠ s := by
    filter_upwards [ae_restrict_of_ae (nolevel x (s:=cosh s-1))] with w hw
    exact fun e => hw (by rw [u37,dist_comm,e])
  have e : (0:ℝ) = ∫ _ in L, (0:ℝ) := by simp
  rw [e]
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => ((j:ℝ)+j)^2)
  · exact Eventually.of_forall fun y => (diff_int _ _ _ h).aestronglyMeasurable
  · filter_upwards with y
    filter_upwards with w
    rw [Real.norm_of_nonneg (sq_nonneg _),←sq_abs]
    apply pow_le_pow_left₀ (abs_nonneg _)
    rw [diff,abs_le]
    constructor <;> linarith [clip_le j (dist y w),clip_le j (dist x w),
      ((allow j).2 (dist y w)).1,((allow j).2 (dist x w)).1]
  · exact integrableOn_const h.measure_lt_top.ne
  filter_upwards [q 0,q j] with w a b
  have v : ContinuousAt (fun y => clip j (dist y w)) x :=
    ContinuousAt.comp (f:=fun y : ℍ => dist y w) (clip_cont j (lt_of_le_of_ne' dist_nonneg a) b) (by fun_prop)
  simpa [diff] using (((show Tendsto (fun y => clip j (dist y w)) (𝓝 x) (𝓝 (clip j (dist x w))) from v).sub_const (clip j (dist x w))).pow 2)

theorem variation (sf : Squarefree n) {K : Set ℍ} (h : IsCompact K) (j : ℕ)
    {ε : ℝ} (b : 0<ε) :
    ∃ I : Finset ℍ, ∀ y ∈ K, ∃ x ∈ I, ∀ f : ℍ → ℂ, Autom33 n false 0 f →
    Continuous f → ∀ u : H n, (u : ℍ → ℂ) =ᵐ[area43 n] f →
    ‖conv (clip j) f y - conv (clip j) f x‖ ≤ ε*‖u‖ := by
  let L := cthickening (j:ℝ) K
  have k : IsCompact L := IsCompact.cthickening h
  obtain ⟨A,a,i⟩ := local_mass sf k
  let δ := ε^2/(A+1)
  have p : 0 < δ := by unfold δ;positivity
  have t (x : ℍ) : ∃ r : ℝ, 0<r ∧ ∀ y ∈ ball x r, (∫ w in L, diff j x y w^2) ≤ δ := by
    obtain ⟨r,u,v⟩ := Metric.mem_nhds_iff.mp ((row_lim j x k).eventually (gt_mem_nhds p))
    exact ⟨r,u,fun _ hy => (v hy).le⟩
  choose r u v using t
  obtain ⟨I,s,fin,l⟩ := h.elim_finite_subcover_image (b:=K) (c:=fun x => ball x (r x))
    (fun _ _ => isOpen_ball) (fun y hy => mem_iUnion₂.mpr ⟨y,hy,mem_ball_self (u y)⟩)
  refine ⟨fin.toFinset,fun y hy => ?_⟩
  obtain ⟨x,hx,hv⟩ := mem_iUnion₂.mp (l hy)
  refine ⟨x,fin.mem_toFinset.mpr hx,fun f j1 c z e => ?_⟩
  have q (y : ℍ) (h : y ∈ K) :
      conv (clip j) f y = ∫ w in L, (clip j (dist y w) : ℂ)*f w := by
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro w hw
    have u : ¬ dist y w ≤ j := fun m =>
      hw (mem_cthickening_of_dist_le _ _ _ _ h (dist_comm w y ▸ m))
    simp [clip,u]
  have m (y : ℍ) : IntegrableOn (fun w => (clip j (dist y w):ℂ)*f w) L := by
    apply ((c.norm.locallyIntegrable.integrableOn_isCompact k).const_mul (j:ℝ)).mono'
      ((Complex.measurable_ofReal.comp ((allow j).1.comp (measurable_const.dist measurable_id))).mul
        c.measurable).aestronglyMeasurable
    filter_upwards with w
    change ‖(clip j (dist y w) : ℂ)*f w‖ ≤ _
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg ((allow j).2 _).1]
    exact mul_le_mul_of_nonneg_right (clip_le _ _) (norm_nonneg _)
  rw [q y hy,q x (s hx),←integral_sub (m y) (m x)]
  simp only [←sub_mul,←Complex.ofReal_sub]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow]
  apply le_trans (b:=δ*(∫ w in L, ‖f w‖^2))
  · apply quad (diff_int j x y k) ((show Continuous (fun w => ‖f w‖^2) from c.norm.pow 2).locallyIntegrable.integrableOn_isCompact k) _ p (v x y hv)
    intro t _
    filter_upwards with w
    change 2*t*‖(diff j x y w : ℂ)*f w‖ ≤ _
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,←sq_abs (diff j x y w)]
    nlinarith [sq_nonneg (t*|diff j x y w|-‖f w‖)]
  apply (mul_le_mul_of_nonneg_left (i f j1 c z e) p.le).trans
  rw [←mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  rw [show δ= ε^2/(A+1) from rfl,div_mul_eq_mul_div,div_le_iff₀ (by positivity : 0<A+1)]
  nlinarith
end MX93
