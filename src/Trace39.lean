import Space38
import Trace35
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

theorem rawTrace39 [Fact p.Prime] (sf : Squarefree (n*p))
    (f : F ∈ atLevel33 cusp38 n h k) (z : ℍ) :
    tr35 n p h k (dilate31 p F) z = action33 p F z := by
  let a := cusp33 regular38
  have cp := Nat.coprime_of_squarefree_mul sf
  have hp := Fact.out (p:=p.Prime)
  unfold tr35 Slash33
  rw [Fintype.sum_option,action33]
  congr 1
  · have e : hd33 (gammaRep33 n p none) z = 1 := by simp [hd33,gammaRep33]
    rw [e,a.forms.one,star_one,one_mul]
    change pull33 _ ((1:G33) • z) = _
    rw [one_smul]
  refine Fintype.sum_equiv (perm33 n p) _ _ ?_
  intro i
  obtain ⟨b,hb,m,e⟩ := change33 cp i z
  rw [value33 p F e,a.auto (left33 sf) f b hb,← m,scalephase33 hp,← mul_assoc,mul_comm (star _),
    unitphase33,one_mul]

theorem matchTrace39 [Fact p.Prime] (sf : Squarefree (n*p))
    (f : F ∈ atLevel33 cusp38 n h k) (g : G ∈ atLevel33 cusp38 n h k)
    (e : ∀ z, pull33 H z = action33 p F z) :
    pet32 (μ33 n) G H = pet32 (μ33 (n*p)) G (dilate31 p F) := by
  let a := cusp33 regular38
  exact (tracePair35 a.forms sf (a.forms.go sf Fact.out f)
    (fun z => (e z).trans (rawTrace39 sf f z).symm) g).symm

theorem twoTrace39 [Fact p.Prime] [Fact q.Prime] (sf : Squarefree (n*p*q))
    (f : F ∈ atLevel33 cusp38 n h k) (g : G ∈ atLevel33 cusp38 n h k)
    (u : H ∈ atLevel33 cusp38 n h k)
    (e : ∀ z, pull33 H z = action33 q F z)
    {Y : Field31} (v : ∀ z, pull33 Y z = action33 p H z) :
    pet32 (μ33 n) G Y = pet32 (μ33 (n*p*q)) G (dilate31 (p*q) F) := by
  let a := cusp33 regular38
  have t : Squarefree (n*q*p) := by rwa [mul_right_comm]
  have hp := Fact.out (p:=p.Prime)
  have l := a.forms.go (left33 t) (Fact.out (p:=q.Prime)) f
  have w := a.forms.go t hp l
  rw [mul_right_comm] at w
  have b (z : ℍ) : pull33 (dilate31 p H) z =
      tr35 (n*p) q h k (dilate31 p (dilate31 q F)) z := by
    rw [traceUp35 sf (dvd_refl p) hp.ne_zero l.2,zoomval33 hp.ne_zero,e,
      rawTrace39 (left33 t) f]
  rw [matchTrace39 (left33 sf) u g v,← tracePair35 a.forms sf w b (a.forms.stay (left33 sf) hp g),
    dildil33]

end Spec
end Estimate
end MX19
