import Range81
import Amplitude81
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

def depth (H : ℕ) (B : ℝ) := 1024 * logScale H^1828 * V H B^8

theorem depth_event (B : ℝ) :
    ∀ᶠ H : ℕ in atTop, depth H B^2 ≤ (MX77.y0 H:ℝ) := by
  filter_upwards [MX53.room53,MX78.y_grows
    ((↑(1830:ℕ)+(|B|+1)*(↑(8:ℕ):ℝ))*(↑(2:ℕ):ℝ))] with H hr hu
  have hp := hr.pos
  have ha : (1024:ℝ) ≤ logScale H^2 := by nlinarith [hr.large]
  have hb : depth H B ≤ logScale H^1830 * V H B^8 := by
    unfold depth
    rw [show (1830:ℕ) = 2+1828 by decide,pow_add]
    gcongr
  apply (pow_le_pow_left₀ (by unfold depth;positivity) hb 2).trans
  rw [V,←Real.rpow_mul_natCast hp.le (|B|+1),←Real.rpow_natCast (logScale H) 1830,
    ←Real.rpow_add hp,←Real.rpow_mul_natCast hp.le]
  exact hu

theorem span_sq (h : Stage H B) (w : Chart H X t M N b Q f)
    (hk : 8≤k) (hs : widen H B^(k+1) ≤ (MX77.y0 H:ℝ)) :
    spanHz H N B k ^ 2 ≤ (N:ℝ)^3 := by
  have ha := span_power h w (by omega : 0<k) hs
  have hn : 1 ≤ (N:ℝ) := by exact_mod_cast w.pos
  have hu := pow_le_pow_left₀ (by have := span_pos h w.pos k;positivity) ha.le 2
  rw [←pow_mul,←pow_mul,mul_comm k] at hu
  have hh := hu.trans (pow_le_pow_right₀ hn (show (k+4)*2 ≤ 3*k by omega))
  rw [pow_mul,pow_mul] at hh
  exact le_of_not_gt fun hgt =>
    (not_lt_of_ge hh) (pow_lt_pow_left₀ hgt (by positivity) (by omega))

theorem shallow (h : Stage H B) (w : Chart H X t M N b Q f) (hk : 8≤k)
    (hs : widen H B^(k+1) ≤ (MX77.y0 H:ℝ)) (hl : depth H B^2 ≤ (MX77.y0 H:ℝ)) :
    depth H B * spanHz H N B k ≤ (N:ℝ)^2 := by
  have hp := hl.trans (Nat.cast_le.mpr w.lo.le)
  have hh := mul_le_mul hp (span_sq h w hk hs) (sq_nonneg _) (Nat.cast_nonneg _)
  rw [←mul_pow,show (N:ℝ)*N^3=((N:ℝ)^2)^2 by ring] at hh
  exact le_of_not_gt fun he =>
    (not_lt_of_ge hh) (pow_lt_pow_left₀ he (sq_nonneg _) (by decide))

end MX81

