import Kernel82
import Height81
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

def height (H : ℕ) (B : ℝ) := cap81 H B / H
def cost82 (H N : ℕ) (B U : ℝ) :=
  ((H:ℝ)/N*logScale H) * (cap81 H B * stretch N U)

theorem cap_one (h : Stage H B) : 1 ≤ cap81 H B :=
  one_le_mul_of_one_le_of_one_le (Real.one_le_rpow h.room.oneL (by norm_num : (0:ℝ)≤600))
    (one_le_pow₀ (oneV h))

theorem cost_pos (h : Stage H B) (hn : 0<N) (hu : 0≤U) : 0<cost82 H N B U := by
  have hh : 0<H := by have := h.room.big;omega
  have hl := h.room.pos
  have hc := cap_one h
  have hr := stretch_one N hu
  unfold cost82; positivity

theorem slope_bound (h : Stage H B) (hn : 0<N) (hu : 0≤U) :
    1+2*π*height H B*(U*(2*H/N)) ≤ cap81 H B * stretch N U := by
  have hh : 0<H := by have := h.room.big; omega
  have hc := cap_one h
  have hp : 4*π ≤ 16 := by linarith [Real.pi_lt_four]
  rw [stretch,mul_add,mul_one]
  apply add_le_add hc
  rw [height]
  calc
    _ = cap81 H B * (4*π*U/N) := by field_simp; ring
    _ ≤ _ := by gcongr

theorem freq_bound (w : Chart H X t M N b Q f) (hx : X<2*H)
    {x : Trip} (hp : N≤x.1) (hf : |(x.2.2:ℝ)|≤U)
    {y : ℝ} (hy : 0≤y ∧ y≤2*M) : |freq X x y| ≤ U*(2*H/N) := by
  have hn := w.pos
  have hm : (M:ℝ)*N ≤ H := by exact_mod_cast (w.scale.2.trans (Nat.div_le_self H 2))
  have h₁ : (X:ℝ)/x.1 ≤ 2*H/N := by
    have h₂ : (X:ℝ) ≤ 2*H := by exact_mod_cast hx.le
    gcongr
  have h₂ : y ≤ 2*H/N := by
    rw [le_div_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_right hy.2 (by positivity)).trans (by linarith)
  have h₃ : |(X:ℝ)/x.1-y| ≤ 2*H/N :=
    abs_le.mpr ⟨by linarith [show 0 ≤ (X:ℝ)/x.1 by positivity],by linarith [hy.1]⟩
  rw [freq,abs_mul]
  exact mul_le_mul hf h₃ (abs_nonneg _) ((abs_nonneg _).trans hf)

end MX82

