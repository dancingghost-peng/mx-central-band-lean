import Real32
import Mathlib.NumberTheory.Modular
import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
import Mathlib.Analysis.Complex.UpperHalfPlane.Measure
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Algebra.Field.ZMod
import Mathlib.MeasureTheory.Group.FundamentalDomain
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
abbrev G33 := SL(2, ℤ)
theorem gamma33 {N : ℕ} {g : G33} : g ∈ Gamma0 N ↔ (N:ℤ) ∣ g 1 0 := by
  rw [Gamma0_mem,ZMod.intCast_zmod_eq_zero_iff_dvd]

theorem sub33 {q N : ℕ} (d : q ∣ N) : Gamma0 N ≤ Gamma0 q :=
  fun _ h => gamma33.mpr ((Int.natCast_dvd_natCast.mpr d).trans (gamma33.mp h))

theorem both33 {q p : ℕ} (cp : Nat.Coprime q p) {g : G33} :
    g ∈ Gamma0 (q*p) ↔ g ∈ Gamma0 q ∧ g ∈ Gamma0 p := by
  rw [gamma33,gamma33,gamma33,Nat.cast_mul]
  refine ⟨fun h => ⟨(dvd_mul_right _ _).trans h,(dvd_mul_left _ _).trans h⟩,fun h => ?_⟩
  exact cp.isCoprime.mul_dvd h.1 h.2

def gammaRep33 (q p : ℕ) : Option (ZMod p) → G33
  | none => 1
  | some i => ⟨!![1,(i.val:ℤ);(q:ℤ), q*(i.val:ℤ)+1],by simp [Matrix.det_fin_two];ring⟩

theorem rep_mem33 (q p : ℕ) (i : Option (ZMod p)) : gammaRep33 q p i ∈ Gamma0 q := by
  cases i
  · exact (Gamma0 q).one_mem
  · rw [gamma33];change (q:ℤ) ∣ (q:ℤ);exact dvd_refl _

theorem bottom33 (g h : G33) :
    (g*h⁻¹ : G33) 1 0 = g 1 0*h 1 1 - g 1 1*h 1 0 := by
  change (g.val * (h⁻¹).val : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = _
  rw [Matrix.SpecialLinearGroup.SL2_inv_expl,Matrix.mul_apply,Fin.sum_univ_two]
  change g 1 0 * h 1 1 + g 1 1 * (-h 1 0) = _
  ring

theorem line33 {p : ℕ} [Fact p.Prime] (g : G33) (q : ℕ) (i : ZMod p) :
    g * (gammaRep33 q p (some i))⁻¹ ∈ Gamma0 p ↔
      (g 1 0:ZMod p) * (q*i+1) - (g 1 1:ZMod p)*q = 0 := by
  rw [Gamma0_mem,bottom33]
  change ((g 1 0*((q:ℤ)*i.val+1) - g 1 1*q:ℤ):ZMod p) = 0 ↔ _
  push_cast
  rw [ZMod.natCast_zmod_val]

theorem choose33 {p q : ℕ} [Fact p.Prime] (cp : Nat.Coprime q p)
    {g : G33} (hg : g ∈ Gamma0 q) :
    ∃ i, g * (gammaRep33 q p i)⁻¹ ∈ Gamma0 (q*p) := by
  have hp := Fact.out (p:=p.Prime)
  have hq : (q:ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact hp.coprime_iff_not_dvd.mp cp.symm
  by_cases c : (g 1 0:ZMod p) = 0
  · refine ⟨none, (both33 cp).mpr ?_⟩
    simpa [gammaRep33] using And.intro hg (Gamma0_mem.mpr c : g ∈ Gamma0 p)
  let i : ZMod p := (g 1 1:ZMod p)/(g 1 0:ZMod p) - (q:ZMod p)⁻¹
  refine ⟨some i, (both33 cp).mpr ⟨(Gamma0 q).mul_mem hg ((Gamma0 q).inv_mem (rep_mem33 q p _)),?_⟩⟩
  rw [line33];unfold i;field_simp;ring

end Spec

end Estimate
end MX19
