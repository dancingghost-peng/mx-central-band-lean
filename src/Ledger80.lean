import Gain80
import Uniform80
open Finset Filter
noncomputable section
namespace MX80
open MX Real MX79
open ArithmeticFunction
open MX53 (tau tn)
open MX76 (U Env slack76 environs)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
variable {H X M N m n p q r g t a b l u i j d : ℕ}
variable {P Q S : Finset ℕ} {G A B : ℝ} {c f : ℕ → ℝ}

def per (H M N : ℕ) (B : ℝ) :=
  logScale H^41 * (((H:ℝ)*V H B^2)/M) / energy H N B

theorem per_pos (h : Stage H B) (hn : 0<N) (M : ℕ) : 0 ≤ per H M N B := by
  have := eng h hn
  have := h.room.pos
  unfold per;positivity

theorem pay (h : Stage H B) (w : Chart H X t M N b Q f) :
    (H:ℝ)*V H B^2 * ((2*(N:ℝ))^2 * (2*per H M N B)) ≤
      (H:ℝ)*N / logScale H^(313:ℝ) := by
  have hh := h.small.bigR
  have hp := oneV h
  have hl := h.room.pos
  have hm : 0<M := (mem_Icc.mp w.top.1).1
  have hn : 1 ≤ (N:ℝ) := by exact_mod_cast w.pos
  have hk : 8*(H:ℝ) ≤ M*(N:ℝ)^2*logScale H^146 := by
    calc
      _ ≤ 8*((M:ℝ)*N*logScale H^21) :=
        mul_le_mul_of_nonneg_left (height h w) (by norm_num)
      _ ≤ logScale H*((M:ℝ)*((N:ℝ)^2)*logScale H^145) := by
        gcongr
        · linarith [h.room.large]
        · nlinarith
        · exact h.room.oneL
        · decide
      _ = _ := by ring
  rw [per,energy,show (313:ℝ) = ↑(313:ℕ) by norm_num,Real.rpow_natCast]
  field_simp
  <;> convert hk using 1 <;> ring

theorem cut_size (h : Stage H B) (w : Chart H X t M N b Q f)
    (hq : q ∈ MX48.moduli H X B) (hd : d ∈ MX48.moduli H X B) (k : ℕ) :
    radius H M (q.lcm d) (gain H N B k) ≤
      (N:ℝ) * V H B^2 * logScale H^41 * gain H N B k := by
  have hm : 0<M := (mem_Icc.mp w.top.1).1
  have hl := h.room.pos
  have ha := (lV h hq hd).trans (mul_le_mul_of_nonneg_right (height h w) (sq_nonneg _))
  rw [radius]
  apply mul_le_mul_of_nonneg_right _ (gain_pos h w.pos k).le
  apply (mul_le_mul_of_nonneg_right ha (by positivity : (0:ℝ) ≤ logScale H^20/M)).trans
  exact le_of_eq (by field_simp <;> ring)

end MX80

