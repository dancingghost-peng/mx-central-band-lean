import Fold91
import Rect91
open MeasureTheory Filter Set Real
open scoped Topology UpperHalfPlane ENNReal ContDiff MatrixGroups ComplexInnerProductSpace Classical
noncomputable section
namespace MX91
open MX MX18 MX19 MX19.Estimate MX19.Estimate.Spec CongruenceSubgroup
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
variable {n : ℕ} {sf : Squarefree n}

variable {s t : ℝ}

def weight (n : ℕ) (s t : ℝ) (b : G33) (w : ℍ) :=
  if b⁻¹ • w ∈ zone n s t then (((b⁻¹ • w : ℍ).im:ℂ)) else 0

theorem box_pos (sf : Squarefree n) (b : G33) (e : s ≤ t) :
    ∃ L : H n →L[ℂ] ℂ, ∀ f : ℍ → ℂ, Autom33 n false 0 f → Continuous f →
      ∀ x : H n, (x : ℍ → ℂ) =ᵐ[area43 n] f →
      L x = ∫ u in s..t, horo43 n (Slash33 false 0 b f) u := by
  have Q : MeasurableSet (zone n s t) :=
    embed33.measurable (measurableSet_Ioc.prod measurableSet_Ioc)
  have h : IsCompact ((fun z : Domain32 => b • up s z) '' (Icc (0:ℝ) n ×ˢ Icc (exp s) (exp t))) :=
    (isCompact_Icc.prod isCompact_Icc).image ((gIso36 b).continuous.comp (upc s))
  have m : Measurable (weight n s t b) :=
    Measurable.ite ((mp33 b⁻¹).measurable Q)
      (Complex.measurable_ofReal.comp (UpperHalfPlane.continuous_im.measurable.comp
        (mp33 b⁻¹).measurable)) measurable_const
  have hk : ∀ z, z ∉ (fun z : Domain32 => b • up s z) '' (Icc (0:ℝ) n ×ˢ Icc (exp s) (exp t)) → weight n s t b z = 0 := by
    intro z hz
    unfold weight
    split
    next h' =>
      exfalso
      apply hz
      refine ⟨xy33 (b⁻¹ • z),Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self h',?_⟩
      dsimp only
      rw [back h',smul_inv_smul]
    rfl
  have w : ∃ C, ∀ z, ‖weight n s t b z‖ ≤ C := by
    refine ⟨exp t,fun z => ?_⟩
    unfold weight
    split
    next h' =>
      rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (UpperHalfPlane.im_pos _)]
      exact h'.2.2
    simpa using (exp_pos t).le
  obtain ⟨L,p⟩ := pairing sf h m hk w
  refine ⟨L,fun f a c x v => ?_⟩
  rw [p f a c x v,←(mp33 b).integral_comp (emb33 b),←vertical n e (contSlash38 c false 0 b),
    ←flat_rect,←integral_indicator Q]
  apply integral_congr_ae
  refine Eventually.of_forall fun z => ?_
  by_cases hz : z ∈ zone n s t <;> simp [weight,hz,Slash33,phase33]

theorem boxes (sf : Squarefree n) : Boxes43 n := by
  intro b t
  rcases le_total 0 t with e|e
  · exact box_pos sf b e
  obtain ⟨L,p⟩ := box_pos sf b e
  refine ⟨-L,fun f a c x v => ?_⟩
  change -(L x) = _
  rw [p f a c x v,intervalIntegral.integral_symm,neg_neg]
end MX91
