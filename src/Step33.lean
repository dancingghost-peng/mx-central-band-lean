import Domain33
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

variable {p q : ℕ} [Fact p.Prime] {D : Set ℍ}
theorem rep_sep33 (cp : Nat.Coprime q p) {i j}
    (h : gammaRep33 q p i * (gammaRep33 q p j)⁻¹ ∈ Gamma0 (q*p)) : i=j := by
  have e := ((both33 cp).mp h).2
  have hq : (q:ZMod p) ≠ 0 := by
    rw [Ne,ZMod.natCast_eq_zero_iff]
    exact (Fact.out (p:=p.Prime)).coprime_iff_not_dvd.mp cp.symm
  cases i <;> cases j
  · rfl
  · rw [line33] at e
    change ((0:ℤ):ZMod p) * _ - ((1:ℤ):ZMod p)*q = 0 at e
    simp [hq] at e
  · rw [show gammaRep33 q p none = 1 from rfl,inv_one,mul_one,Gamma0_mem] at e
    change ((q:ℤ):ZMod p) = 0 at e
    simp [hq] at e
  · rename_i i j
    rw [line33] at e
    change ((q:ℤ):ZMod p)*(q*j+1)-(((q:ℤ)*i.val+1:ℤ):ZMod p)*q=0 at e
    push_cast at e
    rw [ZMod.natCast_zmod_val] at e
    apply congrArg some
    apply mul_left_cancel₀ hq
    apply mul_left_cancel₀ hq
    linear_combination -e

theorem match33 (a : FD33 q D) (cp : Nat.Coprime q p) {i j}
    {g : G33} (hg : g ∈ Gamma0 (q*p)) {z w : ℍ} (hz : z ∈ D) (hw : w ∈ D)
    (eq : g • (gammaRep33 q p i • z) = gammaRep33 q p j • w) :
    i=j ∧ (g=1 ∨ g= -1) := by
  let H := Gamma0 q
  have t := a.unique ((gammaRep33 q p j)⁻¹ * g * gammaRep33 q p i)
    (H.mul_mem (H.mul_mem (H.inv_mem (rep_mem33 _ _ _))
      (sub33 (dvd_mul_right q p) hg)) (rep_mem33 _ _ _)) z hz
    (by simp only [mul_smul,eq,inv_smul_smul,hw])
  have m : gammaRep33 q p j * (gammaRep33 q p i)⁻¹ ∈ Gamma0 (q*p) := by
    rw [show gammaRep33 q p j * (gammaRep33 q p i)⁻¹ =
      gammaRep33 q p j * ((gammaRep33 q p j)⁻¹*g*gammaRep33 q p i)⁻¹ *
        (gammaRep33 q p j)⁻¹ * g by group]
    rcases t with t|t
    · simpa [t] using hg
    · rw [t]
      have neg : (-1:G33) ∈ Gamma0 (q*p) := by
        rw [gamma33];change ((q*p:ℕ):ℤ) ∣ -(0:ℤ);simp
      simpa using (Gamma0 (q*p)).mul_mem neg hg
  have ji := rep_sep33 cp m
  subst j
  refine ⟨rfl,?_⟩
  have hh : g = gammaRep33 q p i * ((gammaRep33 q p i)⁻¹*g*gammaRep33 q p i) *
      (gammaRep33 q p i)⁻¹ := by group
  rw [hh]
  rcases t with t|t <;> simp [t]

def tile33 (q p : ℕ) (D : Set ℍ) (i : Option (ZMod p)) :=
  (fun z : ℍ => gammaRep33 q p i • z) '' D

theorem tiles33 (a : FD33 q D) (cp : Nat.Coprime q p) :
    Pairwise (Function.onFun Disjoint (tile33 q p D)) := by
  intro i j ne
  apply Set.disjoint_left.mpr
  rintro _ ⟨z,hz,rfl⟩ ⟨w,hw,e⟩
  exact ne (match33 a cp (i:=i) (j:=j) (Gamma0 (q*p)).one_mem hz hw
    (by rw [one_smul];exact e.symm)).1

theorem tileMeas33 (a : FD33 q D) (p : ℕ) (i : Option (ZMod p)) :
    MeasurableSet (tile33 q p D i) := (emb33 _).measurableSet_image.mpr a.meas

theorem liftFD33 (a : FD33 q D) (cp : Nat.Coprime q p) :
    FD33 (q*p) (⋃ i, tile33 q p D i) where
  meas := MeasurableSet.iUnion (tileMeas33 a p)
  cover := by
    filter_upwards [a.cover] with z hz
    obtain ⟨g,hg,h⟩ := hz
    obtain ⟨i,hi⟩ := choose33 cp ((Gamma0 q).inv_mem hg)
    refine ⟨gammaRep33 q p i * g,by simpa using (Gamma0 (q*p)).inv_mem hi,?_⟩
    exact Set.mem_iUnion.mpr ⟨i,g • z,h,(mul_smul _ _ _).symm⟩
  unique := by
    intro g hg z hz hw
    obtain ⟨i,w,h,rfl⟩ := Set.mem_iUnion.mp hz
    obtain ⟨j,v,hv,e⟩ := Set.mem_iUnion.mp hw
    exact (match33 a cp (i:=i) (j:=j) hg h hv e.symm).2

end Spec

end Estimate
end MX19
