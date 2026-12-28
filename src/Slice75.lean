import Norm75
open Finset Filter
noncomputable section
namespace MX75
open MX MX19 MX19.Estimate MX19.Estimate.Spec
open MX72 (centralTags)
open MX73 (allowed primes liftD changes old price)
open MX74 (floorSide gap chargeTag Sieve)
open Real
open scoped FourierTransform Classical ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 20000
variable {H d X M N l u R Z r W k t : ℕ} {P : Finset ℕ} {B : ℝ}

open MX54 (Ch prim LS)
open MX55 (barrier size)
open MX72 (keep D)
open MX48 (Ax)
variable {a b : ℕ → ℂ} {v q Y j : ℕ} {e : Ax} {Q : Finset ℕ}

variable {f g : (s : ℕ) → Ch s → ℂ}
open MX74 (I J m0 n0 number_zero step_mass weight period lowerWave upperWave)
open MX73.Shift (E)
variable {A C : Finset Two}

open MX74 (col_step)
theorem split_step {m n : ℕ} (hm : m ∈ Icc 1 M) (hn : 0 < n) (t : ℕ) :
    (if m*n ≤ t then (1:ℂ) else 0) = ∑ h ∈ range (period M),
      MX74.weight M h * (lowerWave M h m * upperWave M t h n) := by
  let a := m+(MX74.midpoint M-MX74.arg M t n)
  have hu : m ≤ 2*M := by have := (mem_Icc.mp hm).2;omega
  have hx : MX74.arg M t n ≤ 2*M := min_le_left _ _
  have hp : 0 < a := by unfold a MX74.midpoint;omega
  have he : a < period M := by unfold a MX74.midpoint period;omega
  have hc : a ≤ MX74.midpoint M ↔ m*n ≤ t := by
    rw [←Nat.le_div_iff_mul_le hn]
    have heq : MX74.arg M t n + (MX74.midpoint M - MX74.arg M t n) = MX74.midpoint M :=
      Nat.add_sub_of_le (by unfold MX74.midpoint;omega)
    have hg : m+(MX74.midpoint M-MX74.arg M t n) ≤ MX74.arg M t n + (MX74.midpoint M-MX74.arg M t n) ↔ m ≤ t/n := by
      rw [Nat.add_le_add_iff_right,MX74.arg,le_min_iff,and_iff_right hu]
    rw [heq] at hg
    exact hg
  apply Eq.trans (b:=MX74.column (fun _ => 1) (MX74.midpoint M) (period M) a)
  · rw [col_step hp he];exact if_congr hc.symm rfl rfl
  rw [MX74.invert (MX74.pc M)]
  apply sum_congr rfl
  intro h _
  unfold a upperWave lowerWave MX74.weight E
  rw [Nat.cast_add,add_mul,add_div,AddChar.map_add_eq_mul,Circle.coe_mul]


def slice (A C : Finset Two) (t q : ℕ) (χ : Ch q) :=
  ∑ i ∈ A, ∑ j ∈ C, if times i * times j ≤ t then χ (↑(times i * times j) : ZMod q) else 0

def columnWeight (A : Finset Two) (f : ℕ → ℂ) (m : ℕ) := (MX74.number A m:ℂ)*f m

theorem w_eq (hs : A.image times ⊆ Icc 1 M) (u : ℕ → ℂ) (χ : Ch q) :
    (∑ i ∈ A, u (times i)*χ (times i)) = wave (columnWeight A u) M χ := by
  rw [MX74.compress hs (fun i => u i * χ i)]
  simp only [wave,columnWeight,mul_assoc]

theorem w_le (h : MX53.Room H) (ha : MX74.admissible H A) {u : ℕ → ℂ}
    (hu : ∀ i, ‖u i‖ = 1) (m : ℕ) :
    ‖columnWeight A u m‖ ≤ MX53.B := by
  rw [columnWeight,norm_mul,hu,mul_one,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (by unfold MX74.number;positivity : 0 ≤ MX74.number A m)]
  exact MX74.few h ha m

def part (A C : Finset Two) (M N t h : ℕ) :=
  cross M N (columnWeight A (lowerWave M h)) (columnWeight C (upperWave M t h))

theorem split_slice (ha : A.image times ⊆ Icc 1 M) (hc : C.image times ⊆ Icc 1 N)
    (t : ℕ) (χ : Ch q) :
    slice A C t q χ = ∑ h ∈ range (period M), MX74.weight M h * part A C M N t h q χ := by
  simp only [part,cross,←w_eq ha,←w_eq hc,sum_mul,mul_sum]
  rw [slice,sum_comm (s:=A),sum_comm (s:=range (period M))]
  apply sum_congr rfl
  intro j hj
  rw [sum_comm (s:=range (period M))]
  apply sum_congr rfl
  intro i hi
  have h1 := ha (mem_image_of_mem times hi)
  have h2 := (mem_Icc.mp (hc (mem_image_of_mem times hj))).1
  have he := split_step h1 (show 0 < times j from h2) t
  rw [show (if times i*times j ≤ t then χ (↑(times i*times j) : ZMod q) else 0) =
    (if times i*times j ≤ t then (1:ℂ) else 0)*χ (↑(times i*times j) : ZMod q) by
      split <;> simp,he,sum_mul,Nat.cast_mul,map_mul]
  apply sum_congr rfl
  intro h _
  ring

end MX75
