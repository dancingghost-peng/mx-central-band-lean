import Size83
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

theorem root_step (hn : 0<N) (hk : 0<k) (hs : U^k < (N:ℝ)^(k+4)) :
    U/N ≤ (N:ℝ)^((4:ℝ)/k) := by
  by_contra! bad
  have ht := pow_lt_pow_left₀ bad (by positivity) hk.ne'
  have he : (4:ℝ)/(k:ℝ) * (k:ℝ) = ↑(4:ℕ) := by
    rw [div_mul_cancel₀ _ (by positivity)]
    norm_num
  rw [div_pow,←Real.rpow_mul_natCast (by positivity),he,Real.rpow_natCast,
    lt_div_iff₀ (by positivity),←pow_add,add_comm 4] at ht
  exact hs.not_ge ht.le

theorem mark_N (h : Stage H B) (w : Chart H X t M N b Q f) :
    Mark H N 130000 := by
  have hn := h.small.big
  refine ⟨by exact_mod_cast (show 1≤H by omega),Nat.cast_nonneg _,?_⟩
  rw [unitPow,show (130000:ℝ)/1000000=13/100 by norm_num]
  exact (Nat.cast_le.mpr w.endpts.1).trans w.endpts.2.2

theorem mark_top (hv : Mark H (V H B) 1) : Mark H (MX82.top H B) 500001 := by
  apply (((Mark.base hv.room).rpow (by norm_num : (0:ℝ)≤1/2)).mul hv).weaken
  norm_num

end MX83

