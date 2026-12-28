import Plane33
import Step33
open Finset
open MeasureTheory Real FourierTransform
open scoped FourierTransform ContDiff
noncomputable section
namespace MX19
set_option autoImplicit false
set_option maxHeartbeats 2200000
open MX18
open Filter
open MX
open scoped Classical
namespace Estimate


namespace Spec
open Set

open scoped Topology
open scoped MatrixGroups UpperHalfPlane Modular Pointwise
open CongruenceSubgroup ModularGroup

theorem null33 : volume (𝒟 \ 𝒟ᵒ) = 0 := by
  rw [UpperHalfPlane.volume_eq_lintegral]
  apply setLIntegral_measure_zero
  let B : Set ℝ := {1/2,-(1/2)}
  have hb : volume (Complex.measurableEquivRealProd ⁻¹' (B ×ˢ Set.univ)) = 0 := by
    have m : B.Finite := by simp [B]
    rw [Complex.volume_preserving_equiv_real_prod.measure_preimage
      (m.measurableSet.prod MeasurableSet.univ).nullMeasurableSet]
    change ((volume:Measure ℝ).prod volume) (B ×ˢ Set.univ) = 0
    rw [Measure.prod_prod,m.measure_zero,zero_mul]
  apply measure_mono_null _ (measure_union_null (Measure.addHaar_sphere volume (0:ℂ) 1) hb)
  rintro _ ⟨z,⟨⟨ha,hb'⟩,ho⟩,rfl⟩
  rcases ha.eq_or_lt with e|lt
  · left
    rw [Metric.mem_sphere,dist_zero_right]
    nlinarith [Complex.sq_norm (z:ℂ),norm_nonneg (z:ℂ)]
  right
  have e := (abs_eq (a:=z.re) (b:=1/2) (by norm_num)).mp
    (hb'.eq_or_lt.resolve_right fun l => ho ⟨lt,l⟩)
  exact ⟨e,Set.mem_univ _⟩

theorem start33 : FD33 1 𝒟ᵒ where
  meas := isOpen_fdo.measurableSet
  cover := by
    let _ := count33
    have h : ∀ᵐ z : ℍ, ∀ g:G33, g • z ∉ (𝒟 \ 𝒟ᵒ) := by
      apply ae_all_iff.mpr
      intro g
      apply (mp33 g).quasiMeasurePreserving.ae (p:=fun z => z ∉ (𝒟 \ 𝒟ᵒ))
      simpa only [ae_iff,not_not,Set.ofPred_mem_eq] using null33
    filter_upwards [h] with z hz
    obtain ⟨g,hg⟩ := exists_smul_mem_fd z
    exact ⟨g,gamma33.mpr (by simp),by by_contra hn;exact hz g ⟨hg,hn⟩⟩
  unique _ _ _ hx hy := eq_one_or_neg_one_of_mem_fdo_mem_fdo hx hy

theorem sqind33 {P : ℕ → Prop} (one : P 1)
    (step : ∀ q p, Squarefree (q*p) → p.Prime → P q → P (q*p))
    {N : ℕ} (sf : Squarefree N) : P N := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    by_cases hn : N = 1
    · exact hn.symm ▸ one
    have hp := Nat.minFac_prime hn
    have hd := Nat.minFac_dvd N
    have he := Nat.div_mul_cancel hd
    have ih' := ih _ (Nat.div_lt_self (Nat.pos_of_ne_zero sf.ne_zero) hp.one_lt)
      (sf.squarefree_of_dvd (Nat.div_dvd_of_dvd hd))
    exact he ▸ step _ _ (by rw [he];exact sf) hp ih'

theorem existsFD33 {N : ℕ} (sf : Squarefree N) : ∃ D, FD33 N D := by
  refine sqind33 (P:=fun n => ∃ D,FD33 n D) ⟨_,start33⟩ ?_ sf
  rintro q p h hp ⟨D,hD⟩
  let _ : Fact p.Prime := ⟨hp⟩
  exact ⟨_,liftFD33 hD (Nat.coprime_of_squarefree_mul h)⟩

def region33 (N : ℕ) : Set ℍ :=
  if sf : Squarefree N then (existsFD33 sf).choose else ∅
theorem actual33 {N : ℕ} (sf : Squarefree N) : FD33 N (region33 N) := by
  rw [region33,dif_pos sf];exact (existsFD33 sf).choose_spec
def Ω33 (N : ℕ) := xy33 '' region33 N
abbrev μ33 (N : ℕ) := hyp32 (Ω33 N)

end Spec

end Estimate
end MX19
