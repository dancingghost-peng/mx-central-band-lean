import Cost45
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
open DirichletCharacter
variable {N b l d : ℕ}

def budget45 (B : Expansion45) (A : Arch45) (m : ℕ) (δ : ℝ) :=
  totalCost45 B A m (δ/(m:ℝ)) + totalCost45 B A m ((↑(4*m+1:ℕ)):ℝ) + 1

variable {B : Expansion45} {A : Arch45} {δ : ℝ}
theorem budgetPos45 (s : Fixed45 B) (A : Arch45) (m : ℕ) (δ : ℝ) :
    0 < budget45 B A m δ :=
  add_pos_of_nonneg_of_pos (add_nonneg (totalNonneg45 s _ _ _) (totalNonneg45 s _ _ _)) one_pos

variable [hp : Fact q.Prime] {ψ : AddChar (ZMod q) ℂ}
theorem rawKernel45 (s : Fixed45 B) (A : Arch45) (hm : 1 ≤ m)
    (hψ : ψ ≠ 1) (D : Deligne45 m ψ) (v : ¬ q ∣ N)
    (hn : 0 < N) (hb : 0 < b) (u : 0 < δ) :
    ‖kernel45 B A m N ψ b‖ ≤ budget45 B A m δ * (q:ℝ)^(((m:ℝ)-1)/2+δ) / ((N:ℝ)*b) ∧
    ((q:ℝ)^(2*m+1) ≤ ((N:ℝ)*b)^2 →
      ‖kernel45 B A m N ψ b‖ ≤ budget45 B A m δ / ((N:ℝ)*b)^2) := by
  have hq : 1 ≤ (q:ℝ) := by exact_mod_cast hp.out.one_le
  have hx : 1 ≤ (N:ℝ)*b := by exact_mod_cast (Nat.mul_pos hn hb)
  have h : 0 < (m:ℝ) := by exact_mod_cast hm
  have j := totalNonneg45 s A m (δ/(m:ℝ))
  have k := totalNonneg45 s A m (↑(4*m+1:ℕ))
  constructor
  · refine (kernelNorm45 s A hm hψ D v hn hb (div_pos u h)).trans ?_
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact (mul_le_mul_of_nonneg_left (soft45 hm hq hx u) j).trans
      (mul_le_mul_of_nonneg_right (by unfold budget45;linarith) (by positivity))
  intro hf
  have e : 0 < ((↑(4*m+1:ℕ)):ℝ) := by positivity
  refine (kernelNorm45 s A hm hψ D v hn hb e).trans ?_
  conv_rhs => rw [sq ((N:ℝ)*b),← div_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine (mul_le_mul_of_nonneg_left (far45 hm hq hx hf) k).trans ?_
  rw [← mul_div_assoc,mul_one]
  exact div_le_div_of_nonneg_right (by unfold budget45;linarith) (by positivity)

end Spec
end Estimate
end MX19
