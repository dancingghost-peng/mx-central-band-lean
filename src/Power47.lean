import Source46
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
open DirichletCharacter
open scoped Real
variable {q m N b : ℕ} {a : ℕ → ℂ} {w : ℝ → ℝ} {B : Expansion45}
open scoped ComplexConjugate
variable [Fact q.Prime] {χ : Char45 q} {J : List Local46} {G : ℂ → ℂ}
    {δ : Fin m → ℂ} {ψ : AddChar (ZMod q) ℂ}


def det47 (z : Fin m → ℂ) (t : ℂ) := ∏ i, (1-z i*t)

theorem poly47 (z : Fin m → ℂ) (t : ℂ) :
    det47 z t = ∑ j : Fin (m+1), elem45 z j * t^j.val := by
  unfold det47
  simp only [sub_eq_add_neg,← neg_mul]
  rw [Finset.prod_one_add, Finset.sum_powerset]
  simp only [Finset.card_univ,Fintype.card_fin,Finset.sum_range]
  refine sum_congr rfl fun j _ => ?_
  rw [elem45,Finset.sum_mul]
  refine sum_congr rfl fun U h => ?_
  rw [Finset.prod_mul_distrib,Finset.prod_const,(Finset.mem_powersetCard.mp h).2]

theorem offset47 {f : ℕ → ℂ} {v : ℂ} (h : HasSum f v) (j : ℕ) :
    HasSum (fun k => if j ≤ k then f (k-j) else 0) v := by
  apply (hasSum_nat_add_iff' j).mp
  rw [Finset.sum_eq_zero (fun i hi => if_neg (not_le.mpr (Finset.mem_range.mp hi))),sub_zero]
  simpa using h

variable {p : ℕ} [hp : Fact p.Prime]
theorem rec47 (E : Euler45 a p m) (ha : a 1 = 1) (k : ℕ) :
    (∑ j : Fin (m+1), elem45 E.z j * (if j.val ≤ k then a (p^(k-j.val)) else 0)) =
      if k = 0 then 1 else 0 := by
  have h := E.identity (p^k)
  have e : (1:Char45 p) ((p^k:ℕ) : ZMod p) * a (p^k) = if k = 0 then 1 else 0 := by
    cases k with
    | zero => simp [ha]
    | succ k => simp [pow_succ,MulChar.map_zero]
  rw [← e,h]
  refine sum_congr rfl fun j _ => ?_
  simp only [Nat.pow_dvd_pow_iff_le_right hp.out.one_lt]
  by_cases h : j.val ≤ k
  · simp only [if_pos h,Nat.pow_div h hp.out.pos]
  · simp only [if_neg h]


def coeffLaw47 (a : ℕ → ℂ) (p : ℕ) (z : Fin m → ℂ) : Prop :=
  ∀ k : ℕ, (∑ j : Fin (m+1), elem45 z j * (if j.val ≤ k then a (p^(k-j.val)) else 0)) =
    if k = 0 then 1 else 0

omit hp in
theorem powerInv47 {z : Fin m → ℂ} (law : coeffLaw47 a p z) {t : ℂ}
    (h : Summable fun k => a (p^k) * t^k) :
    det47 z t * (∑' k, a (p^k) * t^k) = 1 := by
  have g (j : Fin (m+1)) := (offset47 h.hasSum j.val).mul_left (elem45 z j * t^j.val)
  have u := hasSum_sum (s := Finset.univ) (fun j _ => g j)
  have v : HasSum (fun k : ℕ => if k = 0 then (1:ℂ) else 0)
      (det47 z t * ∑' k, a (p^k) * t^k) := by
    rw [poly47,Finset.sum_mul]
    refine u.congr_fun fun k => ?_
    have e : (if k = 0 then (1:ℂ) else 0) = (if k = 0 then (1:ℂ) else 0)*t^k := by
      by_cases b : k = 0 <;> simp [b]
    rw [e,← law,Finset.sum_mul]
    refine sum_congr rfl fun j _ => ?_
    by_cases b : j.val ≤ k
    · simp only [if_pos b]
      rw [show t^k = t^j.val * t^(k-j.val) from (by rw [← pow_add, Nat.add_sub_of_le b])]
      ring
    · simp [b]
  exact v.unique (hasSum_ite_eq 0 (1:ℂ))

theorem powerEuler47 (E : Euler45 a p m) (ha : a 1 = 1) {t : ℂ}
    (h : Summable fun k => a (p^k) * t^k) :
    (∑' k, a (p^k) * t^k) = (det47 E.z t)⁻¹ := by
  exact (inv_eq_of_mul_eq_one_right (powerInv47 (rec47 E ha) h)).symm

end Spec
end Estimate
end MX19
