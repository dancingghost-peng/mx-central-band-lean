import Stage80
import Edge80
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

variable {k : ℕ}
theorem eng (h : Stage H B) (hn : 0<N) : 1 ≤ energy H N B := by
  have hn' : 1 ≤ (N:ℝ) := by exact_mod_cast hn
  exact one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hn') (one_le_pow₀ (oneV h)))
    (one_le_pow₀ h.room.oneL)

theorem gain_eq (h : Stage H B) (hn : 0<N) (hk : 0<k) :
    gain H N B k ^ k = energy H N B := by
  have ht := eng h hn
  rw [gain,←Real.rpow_mul_natCast (by positivity),inv_mul_cancel₀ (by positivity),Real.rpow_one]

theorem gain_pos (h : Stage H B) (hn : 0<N) (k : ℕ) : 0 < gain H N B k := by
  have ht := eng h hn
  unfold gain; positivity

theorem volume (h : Stage H B) (hn : (N:ℝ) ≤ MX48.cut H) :
    energy H N B * logScale H^41 * (N:ℝ) ≤ H := by
  have hi := h.small.bigR
  have hh : (N:ℝ)^4 ≤ (H:ℝ)^(52/100:ℝ) := by
    apply (pow_le_pow_left₀ (Nat.cast_nonneg N) hn 4).trans
    rw [MX48.cut,←Real.rpow_mul_natCast (by positivity)]
    norm_num
  have hL := h.room.pos
  have ht := oneV h
  rw [energy,show (N:ℝ)^3 * V H B^4 * logScale H^500 * logScale H^41 * (N:ℝ) =
    (N:ℝ)^4 * (V H B^4 * logScale H^541) by ring]
  apply (mul_le_mul hh (budgetV h) (by positivity) (by positivity)).trans
  rw [←Real.rpow_add (by positivity)]
  exact (Real.rpow_le_rpow_of_exponent_le hi.le (by norm_num : (52:ℝ)/100+1/10 ≤ 1)).trans_eq
    (Real.rpow_one _)

theorem height (h : Stage H B) (w : Chart H X t M N b Q f) :
    (H:ℝ) ≤ (M:ℝ)*N*logScale H^21 := by
  have hl := h.room.pos
  have hh := (div_lt_iff₀ (by positivity : (0:ℝ) < 2*logScale H^20)).mp w.scale.1
  rw [pow_succ' _ 20]
  exact hh.le.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (by linarith [h.room.large] : (2:ℝ) ≤ logScale H)
      (by positivity)) (by positivity))

theorem low_radius (h : Stage H B) (w : Chart H X t M N b Q f) (hk : 0<k) :
    radius H M 1 (gain H N B k) ≤ 1 := by
  have hn := w.pos
  have hm : 0<M := (mem_Icc.mp w.top.1).1
  have hL := h.room.pos
  have hg : gain H N B k ≤ energy H N B :=
    Real.rpow_le_self_of_one_le (eng h hn) (inv_le_one_of_one_le₀ (by exact_mod_cast hk))
  have hv := (volume h ((Nat.cast_le.mpr w.endpts.1).trans w.endpts.2.2)).trans (height h w)
  rw [radius,Nat.cast_one,one_mul,div_mul_eq_mul_div,div_le_iff₀ (by positivity),one_mul]
  apply le_trans (mul_le_mul_of_nonneg_left hg (by positivity))
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ)<logScale H^21*N)
  convert hv using 1 <;> ring

end MX80

