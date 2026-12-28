import Budget83
import Cancel83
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

theorem mark_mix (h : Budget H B C₀ C)
    (hu : Mark H X 1000001) (hn : Mark H N 130000) (hp : Mark H x 500001)
    (ht : Mark H y 7) (hj : Mark H z 42) :
    Mark H (shortMix X N x y z) 1998804 := by
  have h₂ := h.num.smaller (by norm_num : (0:ℝ)≤2) (by norm_num)
  have h₃ := h.num.smaller (by norm_num : (0:ℝ)≤3) (by norm_num)
  have h₈ := h.num.smaller (by norm_num : (0:ℝ)≤8) (by norm_num)
  have h₉ := h.num.smaller (by norm_num : (0:ℝ)≤38) (by norm_num)
  have hx : Mark H ((X:ℝ)^MX82.theta) 218751 := by
    apply (hu.rpow (by norm_num [MX82.theta] : (0:ℝ) ≤ MX82.theta)).weaken
    norm_num [MX82.theta]
  have ha := (hx.mul (((h₉.mul (hp.pow 2)).mul (hn.pow 6)).mul ht)).mul hj
  have hb := ((h₈.mul (hp.pow 3)).mul (hn.pow 3)).mul ht
  have hd := ((h₂.mul (hp.pow 2)).mul (hn.pow 4)).mul ht
  apply (Mark.sum3 (a₁:=1998803) (ha.weaken (by norm_num)) (hb.weaken (by norm_num))
    (hd.weaken (by norm_num)) h₃).weaken
  norm_num

theorem mark_front (h : Budget H B C₀ C) (ht : Mark H (stretch N U) 7)
    (hu : 0 ≤ U) :
    Mark H (front H N B U) 79 := by
  have h₂ := h.num.smaller (by norm_num : (0:ℝ)≤2) (by norm_num)
  have hv : Mark H (1+stretch N U) 8 := by
    apply ((h₂.mul ht).smaller (add_nonneg zero_le_one ht.nn)
      (by linarith [stretch_one N hu] : 1+stretch N U ≤ 2*stretch N U)).weaken
    norm_num
  apply ((((h.num.mul h.l).mul (h.v.pow 20)).mul (ht.pow 7)).mul hv).weaken
  norm_num

theorem mark_Y (hn : Mark H N 130000) (ht : Mark H (stretch N U) 7) :
    Mark H (Y82 N U) 520007 := by
  apply ((hn.pow 4).mul ht).weaken
  norm_num

theorem mark_J (h : Budget H B C₀ C) (hu : Mark H X 1000001) (hy : Mark H y 520007) :
    Mark H (divisorMajor (1/100000) C X y) 42 := by
  have h₂ := h.num.smaller (by norm_num : (0:ℝ)≤2) (by norm_num)
  have hr : (0:ℝ)≤1/100000 := by norm_num
  apply ((((h₂.mul hy).rpow hr).mul (h.c.mul (hu.rpow hr))).pow 2).weaken
  norm_num

end MX83

