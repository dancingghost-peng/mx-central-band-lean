import Tame82
import Select82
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

def tax (H N : ℕ) (B U : ℝ) := 4*H*V H B^2 * (32*(N:ℝ)^2*U)

theorem stretch_upper (hn : 0<N) (hs : (N:ℝ) ≤ U) :
    (N:ℝ)*stretch N U ≤ 17*U := by
  rw [stretch,mul_add,mul_one,mul_div_cancel₀ _ (by positivity)]
  linarith

theorem collected (h : Stage H B) (hn : 0<N) (hs : (N:ℝ) ≤ U)
    (he : safety H B * U^3 ≤ (N:ℝ)^4) :
    4096 * logScale H^3632 * V H B^12 * stretch N U^2 * U ≤ (N:ℝ)^2 := by
  have hu := (Nat.cast_nonneg _).trans hs
  have hr := stretch_one N hu
  have hh := pow_le_pow_left₀ (by positivity) (stretch_upper hn hs) 2
  have hl := h.room.pos
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ)<(N:ℝ)^2)
  calc
    _ = (4096 * logScale H^3632 * V H B^12 * U)*((N:ℝ)*stretch N U)^2 := by ring
    _ ≤ (4096 * logScale H^3632 * V H B^12 * U)*(17*U)^2 :=
      mul_le_mul_of_nonneg_left hh (by positivity)
    _ = safety H B * U^3 := by unfold safety;ring
    _ ≤ (N:ℝ)^2*(N:ℝ)^2 := he.trans_eq (by ring)

theorem balance (h : Stage H B) (hn : 0<N) (hs : (N:ℝ) ≤ U)
    (he : safety H B * U^3 ≤ (N:ℝ)^4) :
    2 * (gross H N B U * tax H N B U) ≤ target H N := by
  have hl := h.room.pos
  have hh : 0<H := by have := h.room.big;omega
  have hw := collected h hn hs he
  unfold gross levy pot height cost82 tax cap81 gate target
  rw [show (600:ℝ) = ↑(600:ℕ) by norm_num,Real.rpow_natCast,
    show (313:ℝ) = ↑(313:ℕ) by norm_num,Real.rpow_natCast,
    div_pow (↑H*↑N:ℝ),le_div_iff₀ (by positivity),mul_pow (H:ℝ) (N:ℝ)]
  apply le_trans _ (mul_le_mul_of_nonneg_left hw (sq_nonneg (H:ℝ)))
  exact le_of_eq (by field_simp;ring)

end MX82

