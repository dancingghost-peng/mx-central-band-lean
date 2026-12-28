import Bridge82
import Cover82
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

def field (X N b : ℕ) (S : Finset ℕ) (U : ℝ) (W : Trip → ℂ) (i : Site) :=
  ‖line82 X N b S U W i‖^2
def bill (H : ℕ) (B : ℝ) (z : Block) (F : Site → ℝ) :=
  ∑ i ∈ plane H B, window z i * F i

theorem major (h : Stage H B) (X N b : ℕ) (S : Finset ℕ) (U : ℝ) (W : Trip → ℂ) :
    whole H X N b B S U W ≤
      ∑ z ∈ inputs H B, bill H B z (field X N b S U W) := by
  unfold bill
  rw [sum_comm,whole]
  have hz (i : Site) (z : Block) : 0≤window z i * field X N b S U W i :=
    mul_nonneg (window_rng ..).1 (sq_nonneg _)
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg
    (show panel H B ⊆ plane H B from fun i hi => (panel_cover h hi).1)
    (fun i _ _ => sum_nonneg (fun z _ => hz i z)))
  apply sum_le_sum
  intro i hi
  have hh := panel_cover h hi
  have he : ‖line82 X N b S U W i‖^2 = window (tag i) i * field X N b S U W i := by
    rw [hh.2.2,one_mul]; rfl
  exact he.trans_le (single_le_sum (f:=fun z => window z i * field X N b S U W i)
    (fun z _ => hz i z) hh.2.1)

def gross (H N : ℕ) (B U : ℝ) := levy H N B U * logScale H^604
theorem gross_pos (h : Stage H B) (hn : 0<N) (hu : 0≤U) : 0 < gross H N B U :=
  mul_pos (levy_pos h hn hu) (pow_pos h.room.pos _)

theorem select_block (h : Stage H B) (hm : margin H B) (hn : 0<N) (hu : 0≤U)
    (X b : ℕ) (S : Finset ℕ) (W : Trip → ℂ)
    (hh : target H N < levy H N B U * whole H X N b B S U W) :
    ∃ z ∈ inputs H B, target H N < gross H N B U * bill H B z (field X N b S U W) := by
  have hp := levy_pos h hn hu
  have he := hh.trans_le (mul_le_mul_of_nonneg_left (major h X N b S U W) hp.le)
  by_contra! hf
  have hr := gross_pos h hn hu
  have ht : 0 ≤ target H N := sq_nonneg _
  have hl := h.room.pos
  have hs := sum_le_sum (s:=inputs H B) fun z hz =>
    (le_div_iff₀' hr).mpr (hf z hz)
  rw [sum_const,nsmul_eq_mul] at hs
  apply he.not_ge
  apply (mul_le_mul_of_nonneg_left (hs.trans (mul_le_mul_of_nonneg_right
    (input_count h hm) (div_nonneg ht hr.le))) hp.le).trans
  unfold gross at hr ⊢
  rw [←mul_assoc,mul_div_cancel₀ _ hr.ne']

end MX82

