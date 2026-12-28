import Space33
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

variable {n p : ℕ} [Fact p.Prime]
def lower33 (p : ℕ) [Fact p.Prime] (i : ZMod p) (z : ℍ) : ℍ :=
  ⟨((z:ℂ) + (i.val:ℂ))/p,by
    have hp := (Fact.out (p:=p.Prime)).pos
    have hz := z.im_pos
    generalize i.val = m
    simp [Complex.div_im,Complex.normSq_natCast]
    positivity⟩
def perm33 (n p : ℕ) [Fact p.Prime] : Equiv.Perm (ZMod p) := Equiv.addRight (n:ZMod p)⁻¹

theorem sl33 (g : G33) (z : ℍ) :
    ((g • z : ℍ):ℂ) = ((g 0 0:ℂ)*z + g 0 1) / hd33 g z := by
  rw [UpperHalfPlane.coe_specialLinearGroup_apply]
  simp [hd33]
omit [Fact p.Prime] in
theorem value33 (p : ℕ) (F : Field31) {z w : ℍ} (e : (p:ℂ) * z = (w:ℂ)) :
    pull33 (dilate31 p F) z = pull33 F w := by
  have a := congrArg Complex.re e
  have b := congrArg Complex.im e
  simp only [Complex.mul_re,Complex.mul_im,Complex.natCast_re,Complex.natCast_im,zero_mul,
    sub_zero,add_zero,UpperHalfPlane.coe_re,UpperHalfPlane.coe_im] at a b
  rw [pull33,pull33,dilate31,a,b]

theorem decomp33 (cp : Nat.Coprime n p) (i : ZMod p) :
    ∃ c : ℤ, (n:ℤ) * ((i.val:ℤ) - (perm33 n p i).val) + 1 = p*c := by
  have hn : (n:ZMod p) ≠ 0 := by
    rw [Ne,ZMod.natCast_eq_zero_iff]
    exact (Fact.out (p:=p.Prime)).coprime_iff_not_dvd.mp cp.symm
  change (p:ℤ) ∣ _
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [ZMod.natCast_zmod_val,ZMod.natCast_zmod_val]
  change (n:ZMod p) * (i-(i+(n:ZMod p)⁻¹)) + 1 = 0
  field_simp
  ring

theorem change33 (cp : Nat.Coprime n p) (i : ZMod p) (z : ℍ) :
    ∃ b ∈ Gamma0 n,
      (p:ℂ) * hd33 b (lower33 p (perm33 n p i) z) = hd33 (gammaRep33 n p (some i)) z ∧
      (p:ℂ) * ((gammaRep33 n p (some i) • z : ℍ):ℂ) =
        ((b • lower33 p (perm33 n p i) z : ℍ):ℂ) := by
  obtain ⟨c,hc⟩ := decomp33 cp i
  let j := perm33 n p i
  let b : G33 := ⟨!![(p:ℤ),(i.val:ℤ)-j.val;(n:ℤ),c],by
    rw [Matrix.det_fin_two]
    change (p:ℤ)*c-((i.val:ℤ)-j.val)*n = 1
    unfold j
    linear_combination -hc⟩
  have hp : (p:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out (p:=p.Prime)).ne_zero
  have e : (p:ℂ) * hd33 b (lower33 p j z) = hd33 (gammaRep33 n p (some i)) z := by
    change (p:ℂ)*(((n:ℤ):ℂ)*(((z:ℂ)+j.val)/p)+c) =
      ((n:ℤ):ℂ)*z+(((n:ℤ)*i.val+1:ℤ):ℂ)
    have t := congrArg (fun a:ℤ => (a:ℂ)) hc
    push_cast at t ⊢
    field_simp
    unfold j
    linear_combination -t
  refine ⟨b,gamma33.mpr (dvd_refl (n:ℤ)),e,?_⟩
  rw [sl33,sl33,← e, ← mul_div_assoc, mul_div_mul_left _ _ hp]
  congr 1
  change ((1:ℤ):ℂ)*z+((i.val:ℤ):ℂ) =
    ((p:ℤ):ℂ)*(((z:ℂ)+j.val)/p)+(((i.val:ℤ)-j.val:ℤ):ℂ)
  push_cast
  field_simp
  ring

end Spec

end Estimate
end MX19
