import Invert74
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

def period (M : ℕ) := 4*M+2
def midpoint (M : ℕ) := 2*M+1
def arg (M t n : ℕ) := min (2*M) (t/n)
def weight (M h : ℕ) := cf (fun _ => 1) (midpoint M) (period M) h

theorem pc (M : ℕ) : 0 < period M := by unfold period;omega
theorem mid (M : ℕ) : 0 < midpoint M := by unfold midpoint;omega
theorem half (M : ℕ) : midpoint M ≤ period M := by unfold midpoint period;omega

theorem step_mass (M : ℕ) :
    (∑ h ∈ range (period M), ‖weight M h‖) ≤ 5*(1+log (period M)) := by
  have h : Cyclic 1 (fun _ => 1) := ⟨fun _ => by simp,fun _ => rfl⟩
  apply (cost_cf h (pc M) (Nat.coprime_one_left _) (midpoint M)).trans
  have hc : (midpoint M:ℝ)/period M ≤ 1 := (div_le_one (by exact_mod_cast pc M)).mpr
    (Nat.cast_le.mpr (half M))
  have hl := Real.log_nonneg (by exact_mod_cast pc M : 1 ≤ (period M:ℝ))
  unfold bill
  push_cast;linarith

theorem col_step {i : ℕ} (hi : 0 < i) (ht : i < period M) :
    column (fun _ => 1) (midpoint M) (period M) i =
      if i ≤ midpoint M then 1 else 0 := by
  have hf (j : ℕ) (hj : j ∈ Icc 1 (midpoint M)) :
      Nat.ModEq (period M) j i ↔ j = i := by
    have ha : j < period M := by
      have := (mem_Icc.mp hj).2;unfold midpoint period at *;omega
    rw [Nat.ModEq,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt ht]
  unfold column
  rw [sum_congr (s₂:=Icc 1 (midpoint M))
    (g:=fun j => if j = i then (1:ℂ) else 0) rfl
    (fun j hj => if_congr (hf j hj) rfl rfl)]
  simp [show 1 ≤ i from hi]

def upperWave (M t h n : ℕ) := E (period M) h (midpoint M-arg M t n)
def lowerWave (M h m : ℕ) := E (period M) h m
theorem step_split {m n : ℕ} (hm : m ∈ Icc M (2*M)) (hn : 0 < n) (t : ℕ) :
    (if m*n ≤ t then (1:ℂ) else 0) = ∑ h ∈ range (period M),
      weight M h * (lowerWave M h m * upperWave M t h n) := by
  let a := m+(midpoint M-arg M t n)
  have hu := (mem_Icc.mp hm).2
  have hx : arg M t n ≤ 2*M := min_le_left _ _
  have hp : 0 < a := by unfold a midpoint;omega
  have he : a < period M := by unfold a midpoint period;omega
  have hc : a ≤ midpoint M ↔ m*n ≤ t := by
    rw [←Nat.le_div_iff_mul_le hn]
    have heq : arg M t n + (midpoint M - arg M t n) = midpoint M :=
      Nat.add_sub_of_le (by unfold midpoint;omega)
    have hg : m+(midpoint M-arg M t n) ≤ arg M t n + (midpoint M-arg M t n) ↔ m ≤ t/n := by
      rw [Nat.add_le_add_iff_right,arg,le_min_iff,and_iff_right hu]
    rw [heq] at hg
    exact hg
  apply Eq.trans (b:=column (fun _ => 1) (midpoint M) (period M) a)
  · rw [col_step hp he];exact if_congr hc.symm rfl rfl
  rw [invert (pc M)]
  apply sum_congr rfl
  intro h _
  unfold a upperWave lowerWave weight E
  rw [Nat.cast_add,add_mul,add_div,AddChar.map_add_eq_mul,Circle.coe_mul]

end MX74
