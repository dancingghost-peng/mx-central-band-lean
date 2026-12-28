import Gaussian25
open Finset
open MeasureTheory Real FourierTransform
open scoped FourierTransform ContDiff
noncomputable section
namespace MX19
set_option autoImplicit false
set_option maxHeartbeats 2200000
open MX18
open Filter
open MX
open scoped Classical
namespace Estimate

variable {q X H P s M r : ℕ} {D S : Finset ℕ} {G W Y Z U T V : ℝ} {p : Test}
variable {f : NewLevel q} {B : MX18.Box q P r Y Z D S p}
def kernelBase (A : ℝ) := max 1 (max A (max (A*line8)
    (max (4*π*((∫ t, gauss 1 t)*4^84)) ((∫ t, gauss 1 t)*4^84))))

theorem primary_of_test (f : NewLevel q) (hT : 1 ≤ T) (ht : f.T ≤ 4*T)
    (jp : PoissonJ) (ig : Integrable (gauss 1)) {W A : ℝ}
    (hw : 0 ≤ W) (w : Weil q W) (c : f.C ≤ A*T^184) (h : kernelBase A ≤ U) :
    Primary f (U*T^184) W := by
  simp only [kernelBase,max_le_iff] at h
  have hp := gaussian_power f.ht ig
  have hl : 0 ≤ line8 := integral_nonneg (fun t => by positivity)
  have hn : 0 ≤ ∫ t, gauss 1 t := integral_nonneg (gauss_nn _)
  have hu := h.1
  have g : (∫ t, gauss f.T t) ≤ ((∫ t, gauss 1 t)*4^84)*T^184 := by
    apply hp.2.trans
    have := f.ht
    apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith : 0 ≤ f.T) ht 84) hn).trans
    rw [mul_pow]
    apply le_trans (b:= (4^84*T^184)*(∫ t, gauss 1 t))
    · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hT (by decide)) (by positivity)) hn
    exact le_of_eq (by ring)
  refine ⟨by positivity,hw,w,(l1_cap f).trans ?_,⟨2,by norm_num,jp.bound,hp.1,?_⟩,
    (diagonal_le hp.1).trans ?_⟩
  · apply (mul_le_mul_of_nonneg_right c hl).trans
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right h.2.2.1 (by positivity)
  · apply (mul_le_mul_of_nonneg_left g (by positivity : 0 ≤ π*(2*2))).trans
    rw [← mul_assoc,show π*(2*2)=4*π by ring]
    exact mul_le_mul_of_nonneg_right h.2.2.2.1 (by positivity)
  · exact g.trans (mul_le_mul_of_nonneg_right h.2.2.2.2 (by positivity))

theorem sup_tau {ι : Type} (z : soft H U) (s : Finset ι) (g : ι → ℕ)
    (h : ∀ i ∈ s, g i ≤ H^16) :
    ((s.sup (fun i => (g i).divisors.card):ℕ):ℝ) ≤ U := by
  have := z.big
  apply le_trans (b:=(⌊U⌋₊:ℝ))
  · exact Nat.cast_le.mpr (Finset.sup_le (fun i hi => Nat.le_floor (z.tau (h i hi))))
  exact Nat.floor_le (by positivity)

end Estimate
end MX19
