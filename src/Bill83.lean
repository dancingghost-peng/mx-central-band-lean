import Forecast83
import Terms83
open Finset Filter
noncomputable section
namespace MX83
open MX Real MX79
open MX80 MX81 MX82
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
variable {x y z a₁ a₂ a₃ d₁ d₂ C C₀ ρ : ℝ}

theorem mark_loss (h : Budget H B C₀ C) (hu : X<2*H)
    (w : Chart H X t M N b Q f) (hy : Mark H (Y82 N U) 520007)
    {z : Block} (hz : z ∈ inputs H B) (j : Index) :
    Mark H (MX82.loss (1/100000) C₀ X (C82 z) (D82 z) (Y82 N U)
        (rate N j.2.1) (rate N j.2.2)) 41 := by
  obtain ⟨hd,hd',hc,hc'⟩ := scales_final h.stage h.hm hz
  have hp := mark_top h.v
  have h₁ : Mark H (C82 z) 500001 := hp.smaller (zero_le_one.trans hc) hc'
  have h₂ : Mark H (D82 z) 500001 := hp.smaller (zero_le_one.trans hd) hd'
  have h₃ := ((((h.mark_X hu).mul h₁).mul h₂).mul hy).mul (h.rate w j.2.1)
  have hr : (0:ℝ)≤1/100000 := by norm_num
  apply (h.c0.mul ((h₃.mul (h.rate w j.2.2)).rpow hr)).weaken
  norm_num

theorem per_square (h : Mark H x 1999000) :
    x / (H:ℝ)^2 ≤ (H:ℝ)^(-1/1000:ℝ) := by
  apply (div_le_div_of_nonneg_right h.bound (sq_nonneg _)).trans
  rw [unitPow,←Real.rpow_natCast (H:ℝ) 2,←Real.rpow_sub h.pos]
  norm_num

theorem ratio83 (h : Budget H B C₀ C) (hu : X<2*H)
    (w : Chart H X t M N b Q f) {z : Block} (hz : z ∈ inputs H B) (j : Index) :
    ratio82 (1/100000) C₀ (1/100000) C H X N B (spanHz H N B 100000) z j
      ≤ (H:ℝ)^(-1/1000:ℝ) := by
  have ht := h.stretch_bound w
  have hn := mark_N h.stage w
  have hx := h.mark_X hu
  have hy := mark_Y hn ht
  have hF := mark_front h ht (span_pos h.stage w.pos 100000).le
  have hL := mark_loss h hu w hy hz j
  have hM := mark_mix h hx hn (mark_top h.v) ht (mark_J h hx hy)
  rw [cancel_ratio w.pos]
  apply per_square
  apply ((hF.mul hL).mul hM).weaken
  norm_num

end MX83

