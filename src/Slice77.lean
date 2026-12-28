import Small77
open Finset Filter
noncomputable section
namespace MX77
open MX MX19 MX19.Estimate MX19.Estimate.Spec
open MX48 (tile low high Ax oriented Perm moduli bands band)
open MX55 (active55 size)
open MX72 (keep D Central)
open Real
open scoped FourierTransform Classical ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 20000
variable {H d X M N k j U p r t n m l u q v Y R Z w y z W : ℕ}
variable {e : Ax} {x : Four} {B : ℝ} {P Q : Finset ℕ}

open MX54 (Ch LS)
open MX74 (lowerWave upperWave weight period)
open MX73.Shift (E)
open MX75 (Side split_step cross rate fare expand rate_nn step_factor bill)
variable {A C : Finset Four}
def slice (A C : Finset Four) (t q : ℕ) (χ : Ch q) :=
  ∑ i ∈ A, ∑ j ∈ C, if Four.prod i * Four.prod j ≤ t then χ (↑(Four.prod i * Four.prod j) : ZMod q) else 0

def columnWeight (A : Finset Four) (f : ℕ → ℂ) (m : ℕ) := (number A m:ℂ)*f m

theorem w_eq (hs : A.image Four.prod ⊆ Icc 1 M) (u : ℕ → ℂ) (χ : Ch q) :
    (∑ i ∈ A, u (Four.prod i)*χ (Four.prod i)) = MX75.wave (columnWeight A u) M χ := by
  rw [compress hs (fun i => u i * χ i)]
  simp only [MX75.wave,columnWeight,mul_assoc]

theorem w_le (h : MX53.Room H) (ha : admissible H A) {u : ℕ → ℂ}
    (hu : ∀ i, ‖u i‖ = 1) (m : ℕ) :
    ‖columnWeight A u m‖ ≤ MX53.B := by
  rw [columnWeight,norm_mul,hu,mul_one,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (by unfold number;positivity : 0 ≤ number A m)]
  exact few h ha m

def part (A C : Finset Four) (M N t h : ℕ) :=
  cross M N (columnWeight A (lowerWave M h)) (columnWeight C (upperWave M t h))

theorem split_slice (ha : A.image Four.prod ⊆ Icc 1 M) (hc : C.image Four.prod ⊆ Icc 1 N)
    (t : ℕ) (χ : Ch q) :
    slice A C t q χ = ∑ h ∈ range (period M), MX74.weight M h * part A C M N t h q χ := by
  simp only [part,cross,←w_eq ha,←w_eq hc,sum_mul,mul_sum]
  rw [slice,sum_comm (s:=A),sum_comm (s:=range (period M))]
  apply sum_congr rfl
  intro j hj
  rw [sum_comm (s:=range (period M))]
  apply sum_congr rfl
  intro i hi
  have h1 := ha (mem_image_of_mem Four.prod hi)
  have h2 := (mem_Icc.mp (hc (mem_image_of_mem Four.prod hj))).1
  have he := split_step h1 (show 0 < Four.prod j from h2) t
  rw [show (if Four.prod i*Four.prod j ≤ t then χ (↑(Four.prod i*Four.prod j) : ZMod q) else 0) =
    (if Four.prod i*Four.prod j ≤ t then (1:ℂ) else 0)*χ (↑(Four.prod i*Four.prod j) : ZMod q) by
      split <;> simp,he,sum_mul,Nat.cast_mul,map_mul]
  apply sum_congr rfl
  intro h _
  ring

structure Axis (H Y M : ℕ) (A : Finset Four) : Prop extends Side H Y M where
  rough : admissible H A
  extent : A.image Four.prod ⊆ Icc 1 M

theorem sliced (ls : LS) (h : MX53.Room H) (hm : Axis H Y M A) (hn : Axis H Y N C)
    (hu : Y ≤ H) (hs : Q ⊆ Icc 1 Y) (t : ℕ) :
    fare H Q (slice A C t) ≤ 5*logScale H^2 * (rate H * M*N) := by
  have he : slice A C t = fun q χ => ∑ i ∈ range (period M),
      MX74.weight M i * part A C M N t i q χ := by
    funext s χ
    exact split_slice hm.extent hn.extent t χ
  rw [he]
  apply (expand H Q (range (period M)) (MX74.weight M) (part A C M N t)).trans
  have hr := rate_nn H
  apply le_trans _ (mul_le_mul_of_nonneg_right (step_factor h hm.toSide)
    (by positivity : 0 ≤ rate H * (M:ℝ)*N))
  rw [sum_mul]
  apply sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply bill ls h hm.toSide hn.toSide _ _ hu hs
  · exact w_le h hm.rough (fun m => by simp only [lowerWave,E,Circle.norm_coe])
  exact w_le h hn.rough (fun n => by simp only [upperWave,E,Circle.norm_coe])


end MX77
