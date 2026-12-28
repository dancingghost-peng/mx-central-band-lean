import End41
import Residue23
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
open scoped NNReal
variable {N x y c : ℕ} {sg : ℤ} {s : Seeds32} {ν : ℝ} {H₀ : ℝ → ℂ}
open MX18 MX
open scoped FourierTransform
theorem unitLift42 (u : Fib 1 c) : u.val.z.toNat ∈ unitsK c := by
  have low := u.val.low
  have hi := u.val.high
  have e := u.property
  have h := Int.modEq_iff_dvd.mp u.val.unit_inv.symm
  rw [e,← Int.toNat_of_nonneg low] at h
  exact mem_filter.mpr ⟨mem_range.mpr (by omega),(coprime_of_lift h).natCoprime⟩

def fibEquiv42 (hc : 0 < c) : Fib 1 c ≃ ↥(unitsK c) where
  toFun u := ⟨u.val.z.toNat, unitLift42 u⟩
  invFun z := ⟨⟨c,z.val,hc,one_dvd _,by omega,
    by exact_mod_cast (mem_range.mp (mem_filter.mp z.property).1),
    Nat.gcdA z.val c, (Int.modEq_iff_dvd.mpr (unit_ab z.property)).symm⟩,rfl⟩
  left_inv u := Subtype.ext (UnitIndex.ext u.property.symm (Int.toNat_of_nonneg u.val.low))
  right_inv z := Subtype.ext (Int.toNat_natCast _)

theorem ordinary42 (hc : 0 < c) (x y : ℕ) :
    classic 1 x y c = klSigned 1 x y c := by
  unfold classic klSigned
  rw [← Finset.sum_coe_sort (unitsK c)]
  refine Fintype.sum_equiv (fibEquiv42 hc) _ _ fun u => ?_
  have h := Int.modEq_iff_dvd.mp u.val.unit_inv.symm
  rw [u.property,mul_comm,← Int.toNat_of_nonneg u.val.low] at h
  obtain ⟨j,b⟩ := (lift_iff (unitLift42 u)).mp h
  have e : (u.val.inv:ℝ) - Nat.gcdA u.val.z.toNat c = c*(j:ℝ) := by exact_mod_cast b
  have z : ((u.val.z.toNat:ℕ):ℝ) = u.val.z := by exact_mod_cast Int.toNat_of_nonneg u.val.low
  rw [← Circle.coe_mul,← AddChar.map_add_eq_mul]
  change (𝐞 _ : ℂ) = (𝐞 ((((1:ℤ):ℝ)*x*(u.val.z.toNat:ℝ)+y*invK c u.val.z.toNat)/c) : ℂ)
  have k := character_period ((((1:ℤ):ℝ)*x*(u.val.z.toNat:ℝ)+y*invK c u.val.z.toNat)/c) (y*j)
  refine Eq.trans ?_ k
  apply congrArg (fun t : ℝ => (𝐞 t : ℂ))
  rw [invK,z]
  push_cast
  have cp : (c:ℝ) ≠ 0 := by positivity
  field_simp
  linear_combination (y:ℝ)*e

theorem geometry42 (N x y : ℕ) (W : ℝ → ℂ) :
    geometricSide N (klSigned 1) W x y = geometricSide N (classic 1) W x y := by
  unfold geometricSide
  exact tsum_congr fun c => by split <;> [rw [ordinary42 (by tauto : 0 < c)];rfl]
end Spec
end Estimate
end MX19
