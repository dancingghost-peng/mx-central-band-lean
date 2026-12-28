import Finish80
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
def widen (H : ℕ) (B : ℝ) := V H B^4 * logScale H^500
theorem widen_small (k : ℕ) (B : ℝ) :
    ∀ᶠ H : ℕ in atTop, widen H B^(k+1) ≤ (MX77.y0 H:ℝ) := by
  filter_upwards [MX53.room53,MX78.y_grows (((|B|+1)*↑(4:ℕ)+↑(500:ℕ))*(↑(k+1:ℕ):ℝ))] with H h hs
  have hp := h.pos
  rw [widen,V,←Real.rpow_mul_natCast hp.le,←Real.rpow_natCast (logScale H) 500,
    ←Real.rpow_add hp,←Real.rpow_mul_natCast hp.le]
  exact hs

theorem radius_power (h : Stage H B) (w : Chart H X t M N b Q f)
    (hq : q ∈ MX48.moduli H X B) (hd : d ∈ MX48.moduli H X B) (hk : 0<k)
    (hs : widen H B^(k+1) ≤ (MX77.y0 H:ℝ)) :
    radius H M (q.lcm d) (gain H N B k)^k < (N:ℝ)^(k+4) := by
  have hx := oneV h
  have hl := h.room.oneL
  have hm : 0<M := (mem_Icc.mp w.top.1).1
  have hn := w.pos
  have hg := gain_pos h hn k
  have hz := Nat.lcm_pos (Nat.zero_lt_one.trans (MX48.moduli_gt H X B q hq))
    (Nat.zero_lt_one.trans (MX48.moduli_gt H X B d hd))
  have ha : V H B^2 * logScale H^41 ≤ widen H B :=
    mul_le_mul (pow_le_pow_right₀ hx (by decide)) (pow_le_pow_right₀ hl (by decide))
      (by positivity) (by positivity)
  have hb := cut_size h w hq hd k
  rw [mul_assoc (N:ℝ) (V H B^2)] at hb
  have hu := hb.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg _)) hg.le)
  apply lt_of_le_of_lt (pow_le_pow_left₀ (radius_pos h.room hm hz hg).le hu k)
  rw [mul_pow,gain_eq h hn hk,mul_pow,show energy H N B = (N:ℝ)^3*widen H B by
    unfold energy widen;ring]
  have ht : widen H B^(k+1) < (N:ℝ) := hs.trans_lt (Nat.cast_lt.mpr w.lo)
  calc
    _ = (N:ℝ)^(k+3)*widen H B^(k+1) := by rw [pow_add,pow_succ (widen H B)];ring
    _ < (N:ℝ)^(k+3)*N := by gcongr
    _ = _ := (pow_succ _ _).symm

theorem strict_cut (h : Stage H B) (w : Chart H X t M N b Q f)
    (hq : q ∈ MX48.moduli H X B) (hd : d ∈ MX48.moduli H X B) (hk : 4≤k)
    (hs : widen H B^(k+1) ≤ (MX77.y0 H:ℝ)) :
    radius H M (q.lcm d) (gain H N B k) < (N:ℝ)^2 := by
  by_contra! hu
  have ho : 1 ≤ (N:ℝ) := by exact_mod_cast w.pos
  have hh := pow_le_pow_left₀ (sq_nonneg _) hu k
  rw [←pow_mul] at hh
  exact (not_lt_of_ge ((pow_le_pow_right₀ ho (show k+4 ≤ 2*k by omega)).trans hh))
    (radius_power h w hq hd (by omega) hs)

end MX80

