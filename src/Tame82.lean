import Bridge82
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

def safety (H : ℕ) (B : ℝ) := 4096 * 17^2 * logScale H^3632 * V H B^12
theorem eventual_safety (B : ℝ) :
    ∀ᶠ H : ℕ in atTop, safety H B^2 ≤ (MX77.y0 H:ℝ) := by
  filter_upwards [MX53.room53,MX78.y_grows
    ((↑(3635:ℕ)+(|B|+1)*(↑(12:ℕ):ℝ))*(↑(2:ℕ):ℝ))] with H hr hu
  have hp := hr.pos
  have ha : (4096:ℝ) * 17^2 ≤ logScale H^3 := by
    exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hr.large 3)
  have hb : safety H B ≤ logScale H^3635 * V H B^12 := by
    unfold safety
    rw [show (3635:ℕ) = 3+3632 by decide,pow_add]
    gcongr
  apply (pow_le_pow_left₀ (by unfold safety;positivity) hb 2).trans
  rw [V,←Real.rpow_mul_natCast hp.le (|B|+1),←Real.rpow_natCast (logScale H) 3635,
    ←Real.rpow_add hp,←Real.rpow_mul_natCast hp.le]
  exact hu

theorem span_low (h : Stage H B) (hn : 0<N) (k : ℕ) :
    (N:ℝ) ≤ spanHz H N B k := by
  have hs : 1 ≤ (N:ℝ) := by exact_mod_cast hn
  have hv := oneV h
  have hl := h.room.oneL
  have he : 1 ≤ energy H N B := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hs) (one_le_pow₀ hv)) (one_le_pow₀ hl)
  unfold spanHz
  rw [mul_assoc,mul_assoc]
  apply le_mul_of_one_le_right (by positivity)
  exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hv)
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hl) (Real.one_le_rpow he (by positivity)))

theorem sixth (h : Stage H B) (w : Chart H X t M N b Q f)
    (hk : 24≤k) (hs : widen H B^(k+1) ≤ (MX77.y0 H:ℝ)) :
    spanHz H N B k ^ 6 ≤ (N:ℝ)^7 := by
  have ha := span_power h w (by omega : 0<k) hs
  have hn : 1 ≤ (N:ℝ) := by exact_mod_cast w.pos
  have hu := pow_le_pow_left₀ (by have := span_pos h w.pos k;positivity) ha.le 6
  rw [←pow_mul,←pow_mul,mul_comm k] at hu
  have hh := hu.trans (pow_le_pow_right₀ hn (show (k+4)*6 ≤ 7*k by omega))
  rw [pow_mul,pow_mul] at hh
  exact le_of_not_gt fun hgt =>
    (not_lt_of_ge hh) (pow_lt_pow_left₀ hgt (by positivity) (by omega))

theorem tame (h : Stage H B) (w : Chart H X t M N b Q f)
    (hk : 24≤k) (hs : widen H B^(k+1) ≤ (MX77.y0 H:ℝ))
    (he : safety H B^2 ≤ (MX77.y0 H:ℝ)) :
    safety H B * spanHz H N B k ^ 3 ≤ (N:ℝ)^4 := by
  have hs' := he.trans (Nat.cast_le.mpr w.lo.le)
  have hp := sixth h w hk hs
  have h₁ := mul_le_mul hs' hp (by positivity) (Nat.cast_nonneg _)
  have hz : (safety H B * spanHz H N B k ^ 3)^2 ≤ ((N:ℝ)^4)^2 := by
    rw [mul_pow,←pow_mul,←pow_mul]
    exact h₁.trans_eq (by ring)
  exact le_of_not_gt fun hgt =>
    (not_lt_of_ge hz) (pow_lt_pow_left₀ hgt (by positivity) (by decide))

end MX82

