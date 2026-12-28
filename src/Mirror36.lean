import Domain36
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
open scoped ComplexInnerProductSpace
open Module
variable {R : Ambient33} {m n p q r l k : ℕ} {h : Bool} {F G : Field31} {g b : G33} {f : ℍ → ℂ}

open Matrix

def reflMat36 : GL (Fin 2) ℝ :=
  GeneralLinearGroup.mkOfDetNeZero !![-1,0;0,(1:ℝ)] (by simp [det_fin_two])
def rev36 (z : ℍ) := reflMat36 • z
theorem revval36 (z : ℍ) : (rev36 z:ℂ) = -star (z:ℂ) := by
  have t : ¬ 0 < reflMat36.det.val := by
    change ¬ 0 < det !![-1,0;0,(1:ℝ)]
    simp [det_fin_two]
  rw [rev36,UpperHalfPlane.coe_smul,UpperHalfPlane.σ,if_neg t]
  simp [UpperHalfPlane.num,UpperHalfPlane.denom,reflMat36]

def opposite36 (g : G33) : G33 := ⟨!![g 0 0,-g 0 1;-g 1 0,g 1 1],by
  have a := g.property
  rw [det_fin_two] at a ⊢
  simpa using a⟩
theorem opp36 (g : G33) (z : ℍ) : rev36 (g • z) = opposite36 g • rev36 z := by
  apply UpperHalfPlane.ext
  rw [revval36,sl33,sl33,hd33,hd33,revval36]
  change -star (((g 0 0:ℂ)*z+g 0 1)/((g 1 0:ℂ)*z+g 1 1)) =
    ((g 0 0:ℂ)* -star (z:ℂ)+((-g 0 1:ℤ):ℂ))/(((-g 1 0:ℤ):ℂ)* -star (z:ℂ)+g 1 1)
  rw [star_div₀,← neg_div,star_add,star_add,star_mul,star_mul]
  push_cast
  simp only [star_intCast]
  congr 1 <;> ring

theorem revGeom36 (n : ℕ) : Normal36 n rev36 where
  mp := measurePreserving_smul reflMat36 volume
  emb := measurableEmbedding_const_smul reflMat36
  sq := by
    refine ⟨1,(Gamma0 n).one_mem,?_⟩
    intro z
    rw [one_smul]
    apply UpperHalfPlane.ext
    simp [revval36]
  nor := by
    intro g hg
    exact ⟨opposite36 g,gamma33.mpr (dvd_neg.mpr (gamma33.mp hg)),opp36 g⟩

def mirror36 (h : Bool) (z : ℍ) := if h then z else rev36 z
theorem mirrorGeom36 (n : ℕ) (h : Bool) : Normal36 n (mirror36 h) := by
  cases h
  · exact revGeom36 n
  exact ⟨MeasurePreserving.id volume,MeasurableEmbedding.id,
    ⟨1,(Gamma0 n).one_mem,fun z => (one_smul G33 z).symm⟩,
    fun g hg => ⟨g,hg,fun _ => rfl⟩⟩

theorem mirrorTwice36 (h : Bool) (z : ℍ) : mirror36 h (mirror36 h z) = z := by
  cases h
  · apply UpperHalfPlane.ext
    change (rev36 (rev36 z):ℂ) = _
    rw [revval36,revval36,star_neg,star_star,neg_neg]
  rfl

theorem mirrorZoom36 (h : Bool) (hn : n ≠ 0) (z : ℍ) :
    mirror36 h (zoom33 hn z) = zoom33 hn (mirror36 h z) := by
  cases h
  · apply UpperHalfPlane.ext
    change (rev36 (zoom33 hn z):ℂ) = (n:ℂ)*(rev36 z:ℂ)
    rw [revval36,revval36]
    change -star ((n:ℂ)*z) = _
    rw [star_mul,star_natCast,mul_comm,mul_neg]
  rfl

theorem mirrorAuto36 (a : Autom33 n h k f) :
    Autom33 n h k (f ∘ mirror36 h) := by
  cases h
  · intro g hg z
    have t := a (opposite36 g) (gamma33.mpr (dvd_neg.mpr (gamma33.mp hg))) (rev36 z)
    change f (rev36 (g • z)) = _ * f (rev36 z)
    rw [opp36,t]
    simp [phase33]
  exact a

theorem AL36.mirror (u : AL36 n q g) (a : Autom33 n h k f) :
    (act36 u.nz g h k f) ∘ mirror36 h = act36 u.nz g h k (f ∘ mirror36 h) := by
  cases h
  · have v : AL36 n q (opposite36 g) :=
      ⟨u.nz,u.dvd,by
        change (n:ℤ) ∣ (q:ℤ)*(-g 1 0)
        rw [mul_neg];exact dvd_neg.mpr u.low,u.right⟩
    funext z
    rw [Function.comp_apply,agree36 u v a]
    simp only [act36,Slash33,Function.comp_apply]
    have w : rev36 (zoom33 u.nz z) = zoom33 u.nz (rev36 z) := mirrorZoom36 false _ _
    change star (phase33 false k _) * f (opposite36 g • zoom33 u.nz (rev36 z)) =
      star (phase33 false k _) * f (rev36 (g • zoom33 u.nz z))
    rw [opp36,w]
    simp [phase33]
  rfl

end Spec

end Estimate
end MX19
