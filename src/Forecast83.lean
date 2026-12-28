import Budget83
import Root83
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

theorem Budget.number (h : Budget H B C₀ C) (ha : 0 ≤ x) (hb : x ≤ 38) :
    Mark H x 1 := h.num.smaller ha (hb.trans (by norm_num))

theorem Budget.mark_X (h : Budget H B C₀ C) (hu : X<2*H) :
    Mark H X 1000001 := by
  have he := h.number (by norm_num : (0:ℝ)≤2) (by norm_num)
  have hs : (X:ℝ) ≤ 2*H := by exact_mod_cast hu.le
  apply ((he.mul (Mark.base he.room)).smaller (Nat.cast_nonneg _) hs).weaken
  norm_num

theorem Budget.stretch_bound (h : Budget H B C₀ C) (w : Chart H X t M N b Q f) :
    Mark H (stretch N (spanHz H N B 100000)) 7 := by
  have hn := w.pos
  have hs := span_pos h.stage hn 100000
  have he := span_power h.stage w (by decide : 0<(100000:ℕ)) h.hw
  have hr := root_step hn (by decide : 0<(100000:ℕ)) he
  have hv : Mark H (spanHz H N B 100000/N) 6 := by
    apply (((mark_N h.stage w).rpow (by positivity : (0:ℝ)≤4/↑(100000:ℕ))).smaller
      (by positivity) hr).weaken
    norm_num
  have ht := stretch_upper hn (span_low h.stage hn 100000)
  have hp := stretch_one N hs.le
  have h₁ := h.number (by norm_num : (0:ℝ)≤17) (by norm_num)
  apply ((h₁.mul hv).weaken (by norm_num : (1:ℝ)+6≤7)).smaller (zero_le_one.trans hp)
  rw [←mul_div_assoc,le_div_iff₀ (by positivity),mul_comm _ (N:ℝ)]
  exact ht

theorem Budget.rate (h : Budget H B C₀ C) (w : Chart H X t M N b Q f) (l : Fin 3) :
    Mark H (MX82.rate N l) 260001 := by
  obtain ⟨ha,hb⟩ := rate_range (chart_two h.stage w) l
  have hv := h.number (by norm_num : (0:ℝ)≤2) (by norm_num)
  apply ((hv.mul ((mark_N h.stage w).pow 2)).smaller (zero_le_one.trans ha) hb).weaken
  norm_num

end MX83

