import Shawl82
import ScaleCost82
import Mathlib.Analysis.Complex.ExponentialBounds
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

def top (H : ℕ) (B : ℝ) := (H:ℝ)^(1/2:ℝ)*V H B
def margin (H : ℕ) (B : ℝ) := 2 * gate H * V H B ≤ (H:ℝ)^(1/2:ℝ)
theorem margin_large (B : ℝ) : ∀ᶠ H in atTop, margin H B := by
  filter_upwards [stages B] with H h
  have he := h.small.thin
  have ht := h.small.tiny
  have hv := h.small.loss
  have hx := h.room.one
  have hp := h.room.pos
  have hh := h.small.bigR
  unfold MX49.ε at he ht hv
  rw [margin,gate,V,←Real.log_le_log_iff (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),Real.log_mul (by norm_num) (by positivity),
    Real.log_rpow hp,Real.log_rpow hp,Real.log_rpow (by positivity)]
  linarith [Real.log_nonneg h.room.oneL]

theorem small_top (h : Stage H B) (hm : margin H B) : top H B ≤ H := by
  have hg : 1 ≤ gate H := Real.one_le_rpow h.room.oneL (by norm_num)
  have hx : V H B ≤ (H:ℝ)^(1/2:ℝ) :=
    (le_mul_of_one_le_left (by have := oneV h;positivity) (show 1≤2*gate H by linarith)).trans hm
  rw [top]
  apply (mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ (H:ℝ)^(1/2:ℝ))).trans
  rw [←sq,←Real.rpow_mul_natCast (by positivity),show (1:ℝ)/2*↑(2:ℕ)=1 by norm_num,
    Real.rpow_one]

theorem top_box (h : Stage H B) (hq : q ∈ box H B) : (q:ℝ) ≤ top H B :=
  (Nat.cast_le.mpr (mem_Icc.mp (mem_filter.mp hq).1).2).trans (Nat.floor_le (by have := oneV h; positivity))

def scales (H : ℕ) (B : ℝ) := (box H B).image wraps
theorem scale_ok (h : Stage H B) (hm : margin H B) (ha : A ∈ scales H B) :
    0<A ∧ gate H ≤ A ∧ A ≤ top H B ∧ (H:ℝ)^(1/2:ℝ) ≤ 2*A*V H B := by
  obtain ⟨q,hq,rfl⟩ := mem_image.mp ha
  obtain ⟨hp,h₁,h₂⟩ := wraps_inside (pos_q hq)
  have hv : 0 < V H B := lt_of_lt_of_le zero_lt_one (oneV h)
  have hh := (mem_filter.mp hq).2.trans (mul_le_mul_of_nonneg_right
    (show (q:ℝ)≤2*wraps q by linarith) hv.le)
  refine ⟨hp,?_,by linarith [top_box h hq],hh⟩
  have ht := (mul_le_mul_iff_left₀ hv).mp (le_trans hm hh)
  linarith

end MX82

