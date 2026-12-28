import Kernel25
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
def bits16 (H : ℕ) := Nat.log 2 (H^16)+1
theorem bits16_lt (H : ℕ) : H^16 < 2^bits16 H :=
  Nat.lt_pow_succ_log_self (by decide) _
theorem bits16_cost {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ H : ℕ in atTop, (bits16 H:ℝ)+1 ≤ slack ε H := by
  filter_upwards [slow_log he (18/Real.log 2) 1,eventually_ge_atTop 2] with H h₁ h
  have hp : (0:ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have h₂ : (2:ℝ) ≤ H := by exact_mod_cast h
  have hl := Real.log_le_log (by norm_num : (0:ℝ)<2) h₂
  have h₃ : (2:ℝ)^(Nat.log 2 (H^16)) ≤ (H:ℝ)^16 := by
    exact_mod_cast Nat.pow_log_le_self 2 (by positivity : H^16 ≠ 0)
  have h₄ := Real.log_le_log (by positivity) h₃
  rw [Real.log_pow,Real.log_pow] at h₄
  apply le_trans _ h₁
  rw [bits16,Nat.cast_add,Nat.cast_one,pow_one,div_mul_eq_mul_div,le_div_iff₀ hp]
  push_cast at h₄
  linarith

theorem kernel_from_test (z : soft H U) (d : RangeData X P s H D S Y Z)
    (hT : 1 ≤ T) (ht : f.T ≤ 4*T)
    (jp : PoissonJ) (ig : Integrable (gauss 1)) {W A : ℝ}
    (hw : 0 ≤ W) (w : Weil q W) (c : f.C ≤ A*T^184) (h : kernelBase A ≤ U) (wc : W ≤ U)
    (cost : (bits16 H:ℝ)+1 ≤ U) (bn : B.N ≤ H^4) (sl : B.L = bits16 H)
    (ud : B.U = D.sup (fun i => i.divisors.card))
    (wd : B.W = (D ×ˢ S).sup (fun i => (i.1*i.2).divisors.card)) :
    Nonempty (KernelData H X U T f B) := by
  have hh : 1 ≤ H := Nat.pos_of_ne_zero (by
    intro h; have := d.hx; rw [h] at this; norm_num at this; have := d.dom.hx; omega)
  have hx : X^2 ≤ H^16 :=
    (Nat.pow_le_pow_left d.hx 2).trans (by
      rw [← pow_mul];exact pow_le_pow_right₀ hh (by decide : 4*2 ≤ 16))
  have ha : A ≤ U := by simp only [kernelBase,max_le_iff] at h; exact h.2.1
  refine ⟨⟨U*T^184,W,bits16 H,primary_of_test f hT ht jp ig hw w c h,hx.trans_lt (bits16_lt H),
    wc,le_rfl,by linarith,bn,by rwa [sl],?_,?_,
    c.trans (mul_le_mul_of_nonneg_right ha (by positivity))⟩⟩
  · rw [ud]
    exact sup_tau z D id (fun i hi =>
      ((d.dom.left i hi).2.2.1.trans d.hx).trans (pow_le_pow_right₀ hh (by decide)))
  · rw [wd]
    apply sup_tau z _ (fun i : ℕ × ℕ => i.1*i.2)
    intro i hi
    obtain ⟨hi,hj⟩ := mem_product.mp hi
    exact (Nat.mul_le_mul (d.dom.left i.1 hi).2.2.1 (d.dom.right i.2 hj).2.2).trans
      (by rw [← sq];exact hx)

end Estimate
end MX19
