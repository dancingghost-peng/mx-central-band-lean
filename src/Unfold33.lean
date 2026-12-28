import Base33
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

variable {q p : ℕ} [Fact p.Prime] {f : ℍ → ℂ}

theorem left33 {n m : ℕ} (h : Squarefree (n*m)) : Squarefree n :=
  h.squarefree_of_dvd (dvd_mul_right _ _)

theorem unfold33 (sf : Squarefree (q*p)) (st : Stable33 (q*p) f)
    (hi : IntegrableOn f (region33 (q*p))) :
    ∫ z in region33 (q*p), f z =
      ∫ z in region33 q, ∑ i, f (gammaRep33 q p i • z) := by
  have a := actual33 (left33 sf)
  have b := actual33 sf
  have cp := Nat.coprime_of_squarefree_mul sf
  have c := liftFD33 a cp
  have H := (b.domain.integrableOn_iff c.domain st.eff).mp hi
  have J (i : Option (ZMod p)) : IntegrableOn (fun z => f (gammaRep33 q p i • z)) (region33 q) := by
    have hn := H.mono_set (Set.subset_iUnion (tile33 q p (region33 q)) i)
    unfold IntegrableOn tile33 at hn
    rw [← ((mp33 _).restrict_image_emb (emb33 _) _).map_eq,
      (emb33 _).integrable_map_iff] at hn
    exact hn
  rw [b.eq c st,integral_finsetSum _ (fun i _ => J i)]
  unfold IntegrableOn at H
  rw [Measure.restrict_iUnion (tiles33 a cp) (tileMeas33 a p)] at H ⊢
  rw [integral_sum_measure H,tsum_fintype]
  exact sum_congr rfl (fun i _ => (mp33 _).setIntegral_image_emb (emb33 _) f (region33 q))

theorem raise33 (sf : Squarefree (q*p)) (st : Stable33 q f)
    (hi : IntegrableOn f (region33 (q*p))) :
    ∫ z in region33 (q*p), f z = ((p:ℂ)+1) * ∫ z in region33 q, f z := by
  rw [unfold33 sf (fun g h => st g (sub33 (dvd_mul_right q p) h)) hi]
  simp only [fun i => st _ (rep_mem33 q p i),sum_const,card_univ,Fintype.card_option,ZMod.card,
    nsmul_eq_mul,Nat.cast_add,Nat.cast_one,integral_const_mul]

omit [Fact p.Prime] in
theorem factor33 (hp : p.Prime) (sf : Squarefree (q*p)) :
    degree32 (q*p) = degree32 q * ((p:ℝ)+1) := by
  unfold degree32
  rw [Nat.primeFactors_mul (left33 sf).ne_zero hp.ne_zero,
    prod_union (Nat.coprime_of_squarefree_mul sf).disjoint_primeFactors,hp.primeFactors,
    Finset.prod_singleton]

end Spec

end Estimate
end MX19
