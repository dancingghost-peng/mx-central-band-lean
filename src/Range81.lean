import Width80
open Finset Filter
noncomputable section
namespace MX81
open MX Real MX79
open MX80
open scoped FourierTransform ComplexConjugate
open MX53 (tau tn)
open MX76 (Env slack76 environs)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
variable {H X M N m n p q r g t a b k s w v l u i j d : ℕ}
variable {P Q S : Finset ℕ} {G A B U : ℝ} {c f : ℕ → ℝ}

def spanHz (H N : ℕ) (B : ℝ) (k : ℕ) :=
  (N:ℝ)* V H B^2 * logScale H^41 * gain H N B k

theorem span_pos (h : Stage H B) (hn : 0<N) (k : ℕ) : 0 < spanHz H N B k := by
  have := h.room.pos
  have := oneV h
  have := gain_pos h hn k
  unfold spanHz;positivity

theorem span_power (h : Stage H B) (w : Chart H X t M N b Q f)
    (hk : 0<k)
    (hs : widen H B^(k+1) ≤ (MX77.y0 H:ℝ)) :
    spanHz H N B k^k < (N:ℝ)^(k+4) := by
  have hx := oneV h
  have hl := h.room.oneL
  have hn := w.pos
  have hg := gain_pos h hn k
  have ha : V H B^2 * logScale H^41 ≤ widen H B :=
    mul_le_mul (pow_le_pow_right₀ hx (by decide)) (pow_le_pow_right₀ hl (by decide))
      (by positivity) (by positivity)
  unfold spanHz
  rw [mul_assoc (N:ℝ) (V H B^2)]
  have hu := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg N)) hg.le
  apply lt_of_le_of_lt (pow_le_pow_left₀ (by positivity) hu k)
  rw [mul_pow,gain_eq h hn hk,mul_pow,show energy H N B = (N:ℝ)^3*widen H B by
    unfold energy widen;ring]
  have ht : widen H B^(k+1) < (N:ℝ) := hs.trans_lt (Nat.cast_lt.mpr w.lo)
  calc
    _ = (N:ℝ)^(k+3)*widen H B^(k+1) := by rw [pow_add,pow_succ (widen H B)];ring
    _ < (N:ℝ)^(k+3)*N := by gcongr
    _ = _ := (pow_succ _ _).symm

theorem strict_span (h : Stage H B) (w : Chart H X t M N b Q f)
    (hk : 4≤k)
    (hs : widen H B^(k+1) ≤ (MX77.y0 H:ℝ)) :
    spanHz H N B k < (N:ℝ)^2 := by
  by_contra! hu
  have ho : 1 ≤ (N:ℝ) := by exact_mod_cast w.pos
  have hh := pow_le_pow_left₀ (sq_nonneg _) hu k
  rw [←pow_mul] at hh
  exact (not_lt_of_ge ((pow_le_pow_right₀ ho (show k+4 ≤ 2*k by omega)).trans hh))
    (span_power h w (by omega) hs)
end MX81

