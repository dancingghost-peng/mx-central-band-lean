import Step74
open Finset Filter
noncomputable section
namespace MX74
open MX MX19 MX19.Estimate MX73.Shift
open MX54 (nearInt)
open Real
open scoped FourierTransform Classical ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 20000
variable {H d X M N p r h k U V w T : ℕ} {P : Finset ℕ}

variable {A : Finset ℕ} {α β : ℕ → ℂ} {t : ℕ}
def row (X d p x : ℕ) : ℂ :=
  (residue X (d*p) x:ℂ) - (residue X d x:ℂ) / (p:ℂ)

theorem disc_eq (M : ℕ) (A : Finset ℕ) (α β : ℕ → ℂ) (X d : ℕ) :
    disc M A α β X d =
      ∑ m ∈ Icc M (2*M), ∑ n ∈ A, β m * α n * (residue X d (m*n):ℂ) := by
  simp only [disc,MX73.Shift.raw,MX73.Shift.line_sum,MX73.Shift.pop,
    sum_div,mul_sum,←sum_sub_distrib]
  apply sum_congr rfl
  intro m _
  apply sum_congr rfl
  intro n _
  simp only [ind,Nat.ModEq,residue,Complex.ofReal_sub,apply_ite Complex.ofReal,
    Complex.ofReal_one,Complex.ofReal_zero,Complex.ofReal_div,Complex.ofReal_natCast]
  simp only [mul_sub, mul_ite, mul_one, mul_zero, ite_div,zero_div,mul_one_div]
  by_cases a : m*n%d = X%d <;> simp [a]

theorem inc_eq (M : ℕ) (A : Finset ℕ) (α β : ℕ → ℂ) (X d p : ℕ) :
    inc M A α β X d p =
      ∑ m ∈ Icc M (2*M), ∑ n ∈ A, β m * α n * row X d p (m*n) := by
  simp only [inc,disc_eq,sum_div,row,mul_sub,←mul_div_assoc,sum_sub_distrib]

def cut (M : ℕ) (A : Finset ℕ) (α β : ℕ → ℂ) (X d p t : ℕ) :=
  ∑ m ∈ Icc M (2*M), ∑ n ∈ A,
    if m*n ≤ t then β m * α n * row X d p (m*n) else 0

def fw (M t h : ℕ) (α : ℕ → ℂ) (n : ℕ) := upperWave M t h n * α n
def bw (M h : ℕ) (β : ℕ → ℂ) (m : ℕ) := lowerWave M h m * β m

theorem sep (b : Block H M N A) (α β : ℕ → ℂ) (X d p t : ℕ) :
    cut M A α β X d p t = ∑ h ∈ range (period M),
      weight M h * inc M A (fw M t h α) (bw M h β) X d p := by
  simp only [cut,inc_eq,mul_sum]
  rw [sum_comm (s:=range (period M))]
  apply sum_congr rfl
  intro m hm
  rw [sum_comm (s:=range (period M))]
  apply sum_congr rfl
  intro n hn
  have hp : 0 < n := (mem_Icc.mp (b.size hn)).1
  rw [show (if m*n ≤ t then β m * α n * row X d p (m*n) else 0) =
    (if m*n ≤ t then (1:ℂ) else 0) * (β m * α n * row X d p (m*n)) by split <;> simp,
    step_split hm hp,sum_mul]
  apply sum_congr rfl
  intro h _
  unfold fw bw
  ring

def slab (M : ℕ) (A : Finset ℕ) (α β : ℕ → ℂ) (X d p lo t : ℕ) :=
  ∑ m ∈ Icc M (2*M), ∑ n ∈ A,
    if lo < m*n ∧ m*n ≤ t then β m * α n * row X d p (m*n) else 0

theorem between (M : ℕ) (A : Finset ℕ) (α β : ℕ → ℂ) (X d p : ℕ) {lo t : ℕ}
    (h : lo ≤ t) :
    slab M A α β X d p lo t = cut M A α β X d p t - cut M A α β X d p lo := by
  simp only [slab,cut,←sum_sub_distrib]
  apply sum_congr rfl
  intro m _
  apply sum_congr rfl
  intro n _
  split_ifs <;> first | omega | ring

end MX74
