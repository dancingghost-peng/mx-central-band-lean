import Frame39
import Trace39
open MeasureTheory Filter Set Real
open scoped Topology UpperHalfPlane ENNReal ContDiff
noncomputable section
namespace MX19
namespace Estimate
namespace Spec
set_option autoImplicit false
set_option maxHeartbeats 900000

open scoped MatrixGroups Modular Pointwise ComplexInnerProductSpace
open CongruenceSubgroup ModularGroup Finset
open scoped Classical
variable {n m i j p q k : ℕ} {h : Bool} {F G H : Field31} {f g : ℍ → ℂ}

def Mode39 (l : ℝ) (f : ℍ → ℂ) : Prop :=
  ∀ t : ℝ, 0 < t → ∀ z : ℍ, radial36 t f z = sigma37 l t * f z

variable {l : ℝ}

theorem Mode39.pre (u : Mode39 l f) {T : ℍ → ℍ} (a : MeasurePreserving T)
    (b : MeasurableEmbedding T) (c : Isometry T) : Mode39 l (f ∘ T) := by
  intro t ht z
  rw [radial36,← c.preimage_ball z t]
  exact (a.setIntegral_preimage_emb b f _).trans (u t ht _)

theorem Mode39.map (u : Mode39 l f) (hn : n ≠ 0) (a : G33) :
    Mode39 l (f ∘ map36 hn a) := by
  have e : map36 hn a = (fun z : ℍ => a • z) ∘ (W33 (one_ne_zero : (1:ℕ) ≠ 0) ∘ W33 hn) := by
    funext z
    simp only [Function.comp_apply,map36]
    congr 1
    apply UpperHalfPlane.ext
    rw [wcoe33,wcoe33,Nat.cast_one]
    change (n:ℂ)*z = _
    field_simp
  apply u.pre _ _ (mapIso36 _ _)
  · rw [e];exact (mp33 a).comp ((wmp33 _).comp (wmp33 _))
  rw [e];exact (emb33 a).comp ((wemb33 _).comp (wemb33 _))

theorem Mode39.dil (u : Mode39 l (pull33 F)) (hn : n ≠ 0) :
    Mode39 l (pull33 (dilate31 n F)) := by
  have t := u.map hn 1
  rw [show pull33 (dilate31 n F) = pull33 F ∘ map36 hn 1 by
    funext z;rw [zoomval33 hn,Function.comp_apply,map36,one_smul]]
  exact t

theorem Mode39.full (u : Mode39 l f) (hn : n ≠ 0) (k : ℕ) :
    Mode39 l (act36 hn ModularGroup.S false k f) := by
  have e : act36 hn ModularGroup.S false k f = f ∘ map36 hn ModularGroup.S := by
    funext z;simp [act36,Slash33,phase33,map36]
  rw [e]
  exact u.map _ _

theorem Mode39.trace [Fact p.Prime] (u : Mode39 l (pull33 F))
    (c : Continuous (pull33 F)) (n k : ℕ) : Mode39 l (tr35 n p false k F) := by
  let A (i : Option (ZMod p)) := fun z : ℍ => gammaRep33 n p i • z
  have e : tr35 n p false k F = fun z => ∑ i, (pull33 F ∘ A i) z := by
    funext z
    simp [tr35,Slash33,phase33,A]
  rw [e]
  intro t ht z
  have b (i : Option (ZMod p)) (_ : i ∈ Finset.univ) :
      Integrable (pull33 F ∘ A i) (volume.restrict (Metric.ball z t)) :=
    ((c.comp (gIso36 _).continuous).continuousOn.integrableOn_compact
      (isCompact_closedBall z t)).mono_set Metric.ball_subset_closedBall
  rw [radial36,integral_finsetSum univ b,mul_sum]
  exact sum_congr rfl (fun i _ => u.pre (mp33 (gammaRep33 n p i)) (emb33 _) (gIso36 _) t ht z)

theorem Mode39.hecke [Fact p.Prime] (u : Mode39 l (pull33 F)) (sf : Squarefree (n*p))
    (v : F ∈ U39 n false k) : Mode39 l (action33 p F) := by
  have hp := Fact.out (p:=p.Prime)
  have c := reg38.cont _ ((cusp33 regular38).forms.go sf hp v).1
  rw [← funext (rawTrace39 sf v)]
  exact (u.dil hp.ne_zero).trace c n k

end Spec
end Estimate
end MX19
