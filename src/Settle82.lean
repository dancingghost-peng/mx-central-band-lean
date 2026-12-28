import Price82
import Equal82
open Finset Filter
noncomputable section
namespace MX82
open MX Real MX79
open MX80 MX81
open MeasureTheory
open scoped FourierTransform ComplexConjugate
open MX53 (tau tn)
open MX76 (Env slack76 environs)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
variable {H X M N m n p q r g t a b k s w v l u i j d : ℕ}
variable {P Q S : Finset ℕ} {G A B U : ℝ} {c f : ℕ → ℝ}

def equalF (X N b : ℕ) (S : Finset ℕ) (U : ℝ) (W : Trip → ℂ) (i : Site) :=
  eqPart X N b i.1 i.2 S U W
def offF (X N b : ℕ) (S : Finset ℕ) (U : ℝ) (W : Trip → ℂ) (i : Site) :=
  diffPart X N b i.1 i.2 S U W

theorem block_eq (H X N b : ℕ) (B : ℝ) (z : Block) (S : Finset ℕ) (U : ℝ)
    (W : Trip → ℂ) :
    bill H B z (field X N b S U W) =
    bill H B z (equalF X N b S U W) + bill H B z (offF X N b S U W) := by
  rw [bill,bill,bill,←sum_add_distrib]
  apply sum_congr rfl
  rintro ⟨q,d⟩ h
  obtain ⟨ha,hb⟩ := mem_product.mp h
  rw [←mul_add]
  exact congrArg (_ * ·) (full_split (space_pos ha) (space_pos hb) X N b S U W)

theorem equal_bound (h : Stage H B) (w : Chart H X t M N b Q f) (hu : 0≤U)
    (hh : U < (N:ℝ)^2) {W : Trip → ℂ} (hw : Slim N U W) (z : Block) (S : Finset ℕ) :
    |bill H B z (equalF X N b S U W)| ≤ tax H N B U := by
  unfold bill
  apply (abs_sum_le_sum_abs ..).trans
  apply le_trans (b:=∑ _i ∈ plane H B, 32*(N:ℝ)^2*U)
  · apply sum_le_sum
    intro i _
    rw [abs_mul,abs_of_nonneg (window_rng ..).1]
    exact (mul_le_of_le_one_left (abs_nonneg _) (window_rng ..).2).trans
      (diagonal w hu hh hw i.1 i.2 S)
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (plane_count h) (by positivity)

theorem over (h : Stage H B) (hm : margin H B) (w : Chart H X t M N b Q f)
    (hn : (N:ℝ)≤U) (hh : U < (N:ℝ)^2) (hs : safety H B * U^3 ≤ (N:ℝ)^4)
    {W : Trip → ℂ} (hw : Slim N U W) (S : Finset ℕ)
    (he : target H N < levy H N B U * whole H X N b B S U W) :
    ∃ z ∈ inputs H B, target H N < 2*(gross H N B U * bill H B z (offF X N b S U W)) := by
  have hu := (Nat.cast_nonneg _).trans hn
  obtain ⟨z,hz,hz'⟩ := select_block h hm w.pos hu X b S W he
  refine ⟨z,hz,?_⟩
  have hg := gross_pos h w.pos hu
  have ha := (le_abs_self _).trans (equal_bound h w hu hh hw z S)
  have hp := balance h w.pos hn hs
  rw [block_eq,mul_add] at hz'
  linarith only [hz',hp,mul_le_mul_of_nonneg_left ha hg.le]

end MX82

