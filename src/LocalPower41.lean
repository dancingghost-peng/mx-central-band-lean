import TraceBound41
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
variable {T a b r s : ℝ} {z w : ℂ}
abbrev Index41 := Fin 5 × Fin 5

def fourth41 (x : ℝ) (i : Fin 5) := x^4 / (x^2)^i.val

def weight41 (J : Finset (Fin 5)) (x : ℝ) (i : Index41) :=
  if i.1 ∈ J ∧ i.2 ∈ J ∧ i.1 ≤ i.2 then fourth41 x i.1 * fourth41 x i.2 else 0

def shell41 (m : ℕ) :=
  (Finset.univ : Finset (Index41 → Fin (m+1))).filter fun u => (∑ i, (u i).val) = m

def local41 (J : Finset (Fin 5)) (x : ℝ) (m : ℕ) :=
  ∑ u ∈ shell41 m, ∏ i, (weight41 J x i)^(u i).val

theorem fourth_eq41 (x : ℝ) (hx : x ≠ 0) (i : Fin 5) :
    fourth41 x i = x^(4-i.val)*(x⁻¹)^i.val := by
  rw [fourth41,div_eq_iff (by positivity),inv_pow,← pow_mul]
  rw [show 2*i.val = i.val+i.val by omega,pow_add, mul_assoc,← mul_assoc ((x^i.val)⁻¹),
    inv_mul_cancel₀ (by positivity),one_mul,← pow_add, Nat.sub_add_cancel (by omega)]

theorem localPower41 (J : Finset (Fin 5)) (mem : 0 ∈ J) (x : ℝ) (m : ℕ) :
    (|x|^8)^m ≤ local41 J x m := by
  let t : Index41 := (0,0)
  let u := fun i : Index41 => if i=t then (⟨m,by omega⟩ : Fin (m+1)) else 0
  have hu : u ∈ shell41 m := by
    rw [shell41,mem_filter]
    refine ⟨mem_univ _,?_⟩
    rw [sum_eq_single t]
    · simp [u]
    · intro i _ ne
      simp [u,ne]
    simp
  have b (i : Index41) : 0 ≤ weight41 J x i := by
    unfold weight41 fourth41
    split <;> positivity
  refine le_trans (le_of_eq ?_) (Finset.single_le_sum (f := fun v : Index41 → Fin (m+1) =>
     ∏ i, (weight41 J x i)^(v i).val) (fun _ _ => prod_nonneg fun i _ => pow_nonneg (b i) _) hu)
  rw [prod_eq_single t]
  · simp [u,t,weight41,mem,fourth41,show |x|^8 = x^4*x^4 by rw [← pow_add,Even.pow_abs (by decide : Even 8)]]
  · intro i _ ne
    simp [u,ne]
  simp
end Spec
end Estimate
end MX19
