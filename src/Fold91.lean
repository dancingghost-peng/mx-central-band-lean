import Sym91
import Mathlib.NumberTheory.ModularForms.ProperlyDiscontinuous
open MeasureTheory Filter Set Real
open scoped Topology UpperHalfPlane ENNReal ContDiff MatrixGroups ComplexInnerProductSpace Classical
noncomputable section
namespace MX91
open MX MX18 MX19 MX19.Estimate MX19.Estimate.Spec CongruenceSubgroup
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
variable {n : ℕ} {sf : Squarefree n}

open Matrix.SpecialLinearGroup

theorem tiles (n : ℕ) {K : Set ℍ} (h : IsCompact K) :
    ∃ T : Finset (eff33 n), ∀ z : ℍ, ∃ U : Finset (eff33 n),
      U.card ≤ T.card ∧ ∀ g : eff33 n, g • z ∈ K → g ∈ U := by
  have r : {g : 𝒮ℒ | ((g • ·) '' K ∩ K).Nonempty}.Finite :=
    ProperlyDiscontinuousSMul.finite_disjoint_inter_image h h
  let P (g : 𝒮ℒ) := MulAction.toPermHom 𝒮ℒ ℍ g
  let E : Set (eff33 n) := {g | ((g • ·) '' K ∩ K).Nonempty}
  have u : E.Finite := by
    apply ((r.image P).preimage (f:=fun g : eff33 n => g.val) (Subtype.val_injective.injOn)).subset
    intro g w
    obtain ⟨b,_,v⟩ := repr33 g
    let t : 𝒮ℒ := ⟨mapGL ℝ b,b,rfl⟩
    have j : P t = g.val := Equiv.ext fun z => (v z).symm
    refine ⟨t,?_,j⟩
    have a : (t • · : ℍ → ℍ) = (g • · : ℍ → ℍ) := funext fun z => congrArg (fun a : Equiv.Perm ℍ => a z) j
    change ((t • ·) '' K ∩ K).Nonempty
    rw [a]; exact w
  refine ⟨u.toFinset,fun z => ?_⟩
  by_cases e : ∃ b : eff33 n, b • z ∈ K
  · obtain ⟨b,hb⟩ := e
    refine ⟨u.toFinset.image (· * b),Finset.card_image_le,fun g hg => ?_⟩
    refine Finset.mem_image.mpr ⟨g*b⁻¹,u.mem_toFinset.mpr ?_,inv_mul_cancel_right _ _⟩
    exact ⟨g • z,⟨_,hb,by simp [mul_smul]⟩,hg⟩
  exact ⟨∅,Nat.zero_le _,fun g hg => (e ⟨g,hg⟩).elim⟩

def periodize (n : ℕ) (k : ℍ → ℂ) (z : ℍ) := ∑' g : eff33 n, k (g • z)
theorem folded (n : ℕ) {K : Set ℍ} (h : IsCompact K) {k : ℍ → ℂ}
    (s : ∀ z, z ∉ K → k z = 0) (b : ∃ C : ℝ, ∀ z, ‖k z‖ ≤ C) :
    ∃ C : ℝ, ∀ z : ℍ, Summable (fun g : eff33 n => ‖k (g • z)‖) ∧
      (∑' g : eff33 n, ‖k (g • z)‖) ≤ C := by
  obtain ⟨T,t⟩ := tiles n h
  obtain ⟨B,v⟩ := b
  have hb : 0 ≤ B := (norm_nonneg _).trans (v center)
  refine ⟨T.card*B,fun z => ?_⟩
  obtain ⟨U,hu,hs⟩ := t z
  have c : ∀ g ∉ U, ‖k (g • z)‖ = 0 := by
    intro g e
    rw [s _ (fun w => e (hs g w)),norm_zero]
  refine ⟨summable_of_ne_finset_zero (s:=U) c,?_⟩
  rw [tsum_eq_sum c]
  calc
    _ ≤ ∑ _g ∈ U, B := Finset.sum_le_sum (fun _ _ => v _)
    _ = U.card * B := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hu) hb

theorem pairing (sf : Squarefree n) {K : Set ℍ} (h : IsCompact K) {k : ℍ → ℂ}
    (m : Measurable k) (s : ∀ z, z ∉ K → k z = 0) (b : ∃ C : ℝ, ∀ z, ‖k z‖ ≤ C) :
    ∃ L : H n →L[ℂ] ℂ, ∀ f : ℍ → ℂ, Autom33 n false 0 f → Continuous f →
      ∀ x : H n, (x : ℍ → ℂ) =ᵐ[area43 n] f → L x = ∫ z, k z * f z := by
  let := finite sf
  obtain ⟨C,u⟩ := folded n h s b
  have m0 (g : eff33 n) : Measurable (fun z : ℍ => k (g • z)) := m.comp (measurable_const_smul g)
  have z : Measurable (periodize n k) := Measurable.tsum m0
  have t : MemLp (fun z => star (periodize n k z)) 2 (area43 n) :=
    MemLp.of_bound (Complex.continuous_conj.measurable.comp z).aestronglyMeasurable C (Eventually.of_forall fun y => by
      rw [norm_star]
      exact (norm_tsum_le_tsum_norm (u y).1).trans (u y).2)
  refine ⟨innerSL ℂ (t.toLp _),fun f a c x e => ?_⟩
  have j : Integrable (fun z => k z * f z) := by
    obtain ⟨B,q⟩ := b
    obtain ⟨M,r⟩ := h.exists_bound_of_continuousOn c.continuousOn
    refine IntegrableOn.integrable_of_forall_notMem_eq_zero (s:=K) ?_ ?_
    · refine (integrableOn_const (μ:=volume) (s:=K) (C:=B*M) h.measure_lt_top.ne).mono' (show Measurable (fun z => k z*f z) from m.mul c.measurable).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem h.measurableSet] with y hy
      rw [norm_mul]
      exact mul_le_mul (q _) (r _ hy) (norm_nonneg _) ((norm_nonneg _).trans (q y))
    · intro y hy; rw [s y hy,zero_mul]
  let B (g : eff33 n) (y : ℍ) := ‖k (g • y)‖ * ‖f y‖
  have l : Integrable (fun y => ∑' g, B g y) (area43 n) := by
    have v : Integrable f (area43 n) := ((Lp.memLp _).ae_eq e).integrable (by norm_num)
    apply (v.norm.const_mul C).mono'
      (Measurable.tsum (fun g => (m0 g).norm.mul c.measurable.norm)).aestronglyMeasurable
    filter_upwards with y
    simp only [Pi.mul_apply,tsum_mul_right,Real.norm_eq_abs]
    rw [abs_of_nonneg (mul_nonneg (tsum_nonneg fun _ => norm_nonneg _) (norm_nonneg _))]
    exact mul_le_mul_of_nonneg_right (u y).2 (norm_nonneg _)
  have v := hasSum_integral_of_dominated_convergence (μ:=area43 n) (F:=fun g y => k (g • y)*f y)
    (f:=fun y => periodize n k y * f y) B
    (fun g => ((m0 g).mul c.measurable).aestronglyMeasurable)
    (fun g => Eventually.of_forall fun y => (norm_mul _ _).le)
    (Eventually.of_forall fun y => (u y).1.mul_right _)
    l (Eventually.of_forall fun y => (u y).1.of_norm.hasSum.mul_right _)
  rw [(actual33 sf).domain.integral_eq_tsum'' _ j]
  simp_rw [(stable36 a).eff]
  refine Eq.trans ?_ v.tsum_eq.symm
  change ⟪t.toLp _,x⟫ = _
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [e,t.coeFn_toLp] with y hy hz
  rw [hz,hy]
  change f y * star (star (periodize n k y)) = _
  rw [star_star,mul_comm]
end MX91
