import Columns43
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

open Module Module.End
def depth43 (n k : ℕ) := (Gamma0 n).index * k / 12
def ph43 (a : ℕ) (x : ℝ) : ℂ := Complex.exp (-2*π*Complex.I*a*x)
def coeff43 (a : ℕ) (f : ℍ → ℂ) : ℂ :=
  ∫ x in (0:ℝ)..1, line38 f (by norm_num : (0:ℝ) < 1) x * ph43 a x

/-- Infinity has width one. The constant coefficient vanishes. -/
def Valence43 : Prop :=
  ∀ {n k}, Squarefree n → 2 ≤ k → Even k → ∀ f : ℍ → ℂ, AtCusps38 n true k f →
    f ≠ 0 → ∃ a : ℕ, 0 < a ∧ a ≤ depth43 n k ∧ coeff43 a f ≠ 0

theorem lineInt43 (a : ℕ) (v : sections43 n true k) :
    IntervalIntegrable (fun x => line38 v.val (by norm_num : (0:ℝ)<1) x * ph43 a x)
      volume 0 1 :=
  ((lineCont38 (base38 v.property.1).cont _).mul
    (show Continuous (ph43 a) by unfold ph43;fun_prop)).intervalIntegrable _ _

def jets43 (n k : ℕ) : sections43 n true k →ₗ[ℂ] (Fin (depth43 n k) → ℂ) where
  toFun v i := coeff43 (i.val+1) v.val
  map_add' x y := by
    funext i
    simp only [coeff43,Pi.add_apply,Submodule.coe_add,line38,add_mul]
    exact intervalIntegral.integral_add (lineInt43 _ x) (lineInt43 _ y)
  map_smul' c x := by
    funext i
    simp only [coeff43,Pi.smul_apply,Submodule.coe_smul_of_tower,smul_eq_mul,line38,
      RingHom.id_apply,mul_assoc,intervalIntegral.integral_const_mul]

theorem jetsInj43 (v : Valence43) (sf : Squarefree n) (k : ℕ) :
    Function.Injective (jets43 n k) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro f w
  apply Subtype.ext
  change f.val = 0
  by_contra ne
  have a := atCusps38 f.property.1 f.property.2
  have b : 2 ≤ k ∧ Even k := by
    by_contra u
    exact ne (funext (a.weight rfl u))
  obtain ⟨j,p,hj,r⟩ := v sf b.1 b.2 f.val a ne
  have u : coeff43 (j-1+1) f.val = 0 :=
    congrFun w (⟨j-1,by omega⟩ : Fin (depth43 n k))
  rw [Nat.sub_add_cancel p] at u
  exact r u

abbrev HolSpace43 (sf : Squarefree n) (k : ℕ) := LinearMap.range (embed43 sf true k)
theorem holFinite43 (v : Valence43) (sf : Squarefree n) (k : ℕ) :
    FiniteDimensional ℂ (HolSpace43 sf k) := by
  have : FiniteDimensional ℂ (sections43 n true k) :=
    FiniteDimensional.of_injective _ (jetsInj43 v sf k)
  exact FiniteDimensional.of_surjective (embed43 sf true k).rangeRestrict (by
    rintro ⟨x,y,rfl⟩
    exact ⟨y,rfl⟩)

def holList43 (v : Valence43) (sf : Squarefree n) (k : ℕ) :
    Listed43 n true k (fun _ => True) (HolSpace43 sf k).subtypeₗᵢ := by
  have := holFinite43 v sf k
  refine list43 true k (fun _ => True) _ ?_
  rintro ⟨x,y,rfl⟩ _
  exact ⟨_,lift43 sf y,trivial,embed43_rep sf y⟩

theorem holFull43 (v : Valence43) (sf : Squarefree n)
    (g : G ∈ finiteLevels38 n true k) :
    ∃ a : Fin (holList43 v sf k).table.d → ℂ,
      (∫ z in region33 n, ‖pull33 G z -
        ∑ j, a j * pull33 ((holList43 v sf k).table.b j) z‖^2) = 0 := by
  rw [finiteEq38,levelsEq38] at g
  let w : sections43 n true k := ⟨pull33 G,g⟩
  let x : HolSpace43 sf k := ⟨embed43 sf true k w,w,rfl⟩
  obtain ⟨a,r⟩ := (holList43 v sf k).full x
  have u : Represents43 x.val G := (square43 sf w).coeFn_toLp
  have z := repError43 u r
  change (∫ z in region33 n, ‖pull33 G z -
    pull33 (∑ j, a j • (holList43 v sf k).table.b j) z‖^2) = ‖x.val-x.val‖^2 at z
  refine ⟨a,?_⟩
  simpa only [pull33,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,sub_self,norm_zero,
    ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow] using z

end Spec
end Estimate
end MX19
