import Reflection36
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
open MeasureTheory Filter Set Real
open scoped Topology UpperHalfPlane ENNReal ContDiff
noncomputable section
namespace MX19
namespace Estimate
namespace Spec
set_option autoImplicit false
set_option maxHeartbeats 900000

open scoped MatrixGroups Modular Pointwise ComplexInnerProductSpace
open CongruenceSubgroup ModularGroup
open scoped Classical
variable {n d k : ℕ} {h : Bool} {f g : ℍ → ℂ}

theorem high38 {z : ℍ} (hz : z ∈ 𝒟) : 1/2 < z.im := by
  have h₁ := hz.1
  have h₂ := abs_le.mp hz.2
  rw [Complex.normSq_apply] at h₁
  change 1 ≤ z.re * z.re + z.im * z.im at h₁
  nlinarith [z.im_pos, mul_nonneg (sub_nonneg.mpr h₂.2) (sub_nonneg.mpr h₂.1)]

theorem volumeBase38 : volume (𝒟ᵒ : Set ℍ) < ⊤ := by
  have hx : IntegrableOn (fun _ : ℝ => (1:ℝ)) (Icc (-1) 1) := integrableOn_const (by simp)
  have hy : IntegrableOn (fun y : ℝ => 1/y^2) (Ioi (1/2)) := by
    apply (integrableOn_Ioi_rpow_of_lt (a:= -((2:ℕ):ℝ)) (by norm_num) (by norm_num : (0:ℝ)<1/2)).congr_fun _ measurableSet_Ioi
    intro y hy
    dsimp only
    rw [Real.rpow_neg (show 0 ≤ y by linarith [show 1/2 < y from hy]),Real.rpow_natCast,one_div]
  have p := Integrable.mul_prod hx hy
  rw [Measure.prod_restrict] at p
  have r : xy33 '' 𝒟ᵒ ⊆ (Icc (-1) 1 ×ˢ Ioi (1/2) : Set (ℝ × ℝ)) := by
    rintro _ ⟨z,hz,rfl⟩
    have e := abs_lt.mp hz.2
    exact ⟨⟨by change -1 ≤ z.re;linarith,by change z.re ≤ 1;linarith⟩,high38 ⟨hz.1.le,hz.2.le⟩⟩
  rw [density33]
  simp only [one_mul] at p
  exact (IntegrableOn.mono_set p r).lintegral_lt_top

theorem volumeLevel38 (sf : Squarefree n) : volume (region33 n) < ⊤ := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 1
    · subst n
      rw [(actual33 sf).domain.measure_eq start33.domain]
      exact volumeBase38
    let p := n.minFac
    have hp : p.Prime := Nat.minFac_prime hn
    have : Fact p.Prime := ⟨hp⟩
    have d : p ∣ n := Nat.minFac_dvd n
    have eq := Nat.div_mul_cancel d
    have b := ih _ (Nat.div_lt_self (Nat.pos_of_ne_zero sf.ne_zero) hp.one_lt)
      (sf.squarefree_of_dvd (Nat.div_dvd_of_dvd d))
    have u := actual33 (sf.squarefree_of_dvd (Nat.div_dvd_of_dvd d))
    have cp := Nat.coprime_of_squarefree_mul (show Squarefree (n/p*p) by rwa [eq])
    have a := liftFD33 u cp
    have A : FD33 n (⋃ i, tile33 (n/p) p (region33 (n/p)) i) := by
      rw [eq] at a
      exact a
    rw [(actual33 sf).domain.measure_eq A.domain]
    apply lt_of_le_of_lt (measure_iUnion_fintype_le volume _)
    apply ENNReal.sum_lt_top.mpr
    intro i _
    let g := gammaRep33 (n/p) p i
    have v := (mp33 g).measure_preimage (tileMeas33 u p i).nullMeasurableSet
    rw [← v]
    change volume ((fun z : ℍ => g • z) ⁻¹' ((fun z : ℍ => g • z) '' region33 (n/p))) < ⊤
    rwa [Set.preimage_image_eq _ (emb33 g).injective]

end Spec
end Estimate
end MX19
