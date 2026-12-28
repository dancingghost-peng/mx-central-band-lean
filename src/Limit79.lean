import Scale79
open Finset Filter
noncomputable section
namespace MX79
open MX Real
open MX53 (tau tn)
open MX76 (U Env slack76 environs)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 20000
variable {H X M N m n p q r g t a b l u i j d : ℕ}
variable {P Q S : Finset ℕ} {G A B : ℝ} {c f : ℕ → ℝ}

structure Assum (H : ℕ) : Prop where
  env : Env H 0
  sw : prefixes H
  power : logScale H^(4002:ℝ) ≤ MX77.y0 H

theorem typical (sw : SW) : ∀ᶠ H : ℕ in atTop, Assum H := by
  filter_upwards [environs 0,scaled sw,MX78.y_grows 4002] with _ e a b
  exact ⟨e,a,b⟩

theorem four (hr : MX53.Room H) : 16 ≤ logScale H := by linarith [hr.large]
theorem correction (h : Assum H) (hx : H ≤ X) (hu : X < 2*H)
    (hn : MX77.y0 H < N) (hq : q ∈ Icc 1 X) :
    2*ell (X*q) ≤ (N:ℝ)/logScale H^(4000:ℝ) := by
  have hr := h.env.room
  have h1 := four hr
  have hp := hr.pos
  obtain ⟨ha,hb⟩ := mem_Icc.mp hq
  have hx' : 0 < (X:ℝ) := by exact_mod_cast (show 0<X by omega)
  have hq' : 0 < (q:ℝ) := by exact_mod_cast ha
  have hX : log X ≤ logScale H :=
    log_le_log hx' (by exact_mod_cast hu.le : (X:ℝ) ≤ 2*H)
  have hq'' := (log_le_log hq' (Nat.cast_le.mpr hb)).trans hX
  have hh : 2*ell (X*q) ≤ logScale H^(2:ℝ) := by
    rw [ell,Nat.cast_mul,Real.log_mul hx'.ne' hq'.ne',Real.rpow_two]
    nlinarith
  rw [le_div_iff₀ (by positivity)]
  apply (mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ logScale H^(4000:ℝ))).trans
  rw [←Real.rpow_add hp,show (2:ℝ)+4000=4002 by norm_num]
  exact h.power.trans (Nat.cast_le.mpr hn.le)

theorem cuts (hr : MX53.Room H) (hn : MX77.y0 H < N)
    (hpow : logScale H^(4002:ℝ) ≤ MX77.y0 H) :
    logScale H^(3000:ℝ) ≤ N := by
  exact (Real.rpow_le_rpow_of_exponent_le hr.oneL (by norm_num :
    (3000:ℝ) ≤ 4002)).trans (hpow.trans (Nat.cast_le.mpr hn.le))

end MX79

