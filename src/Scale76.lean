import Div76
open Finset Filter
noncomputable section
namespace MX76
open MX MX19 MX19.Estimate MX19.Estimate.Spec
open MX72 (centralTags keep)
open MX75 (mass)
open Real
open scoped FourierTransform Classical ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 20000
variable {H d X M N l u R Z r W k t Y v n m p q : ℕ} {P Q : Finset ℕ} {B : ℝ}

open MX72 (carrier pass)
variable {S : Finset Four} {x : Four}

open MX73 (once goodV)
open MX75 (chosen)
open MX72 (switched)
variable {y z w a b i j : ℕ}

variable {L D s A E F : ℝ}

theorem from_box (h : Frame H B L D) (g : Suitable L B s A E F k)
    (hs : 10*D ≤ s) (hl : exp (L/2-D) ≤ (l:ℝ)) (hu : (u:ℝ) ≤ exp (L/2+D))
    (hp : 0<u) :
    Scales H l u (fl s) (fl A) (fl E) (fl F) k (fl (12/1000*L)) 84 (fl s) B := by
  have hD := h.pos
  have hh := h.le
  have hd := h.size
  have hc := g.cap
  have hi := hs.trans g.sa
  have hj := hi.trans g.ab
  have ha := g.bc.trans hc
  have hn := g.sa.trans (g.ab.trans ha)
  have hy := bigfl (by linarith : 2 ≤ s)
  have hn' := low_shift h hu hp
  have hpw := powerfl g.beta
  refine ⟨?_,?_,hy.1,hy.2,mono_fl g.sa,mono_fl g.ab,mono_fl g.bc,mono_fl hc,
    ceiling h,hy.1,hy.2,?_,?_,?_,?_,h.below (hpw.trans (exp_le_exp.mpr (by linarith))),?_⟩
  · exact_mod_cast (exp_pos _).trans_le hl
  · exact_mod_cast (exp_pos _).trans_le hn'
  · apply h.hL.trans
    apply le_trans _ (largefl (by linarith : 0 ≤ s))
    rw [←log_le_iff_le_exp (by linarith : 0 < L)]
    linarith [h.d128]
  · apply (smallfl F).trans
    rw [MX48.cut,Real.rpow_def_of_pos h.hp,exp_le_exp]
    linarith [h.Hlog]
  · exact h.band hs hn ((exp_le_exp.mpr (by linarith)).trans hl)
      (hu.trans (exp_le_exp.mpr (by linarith)))
  · apply h.band hj ha hn'
    rw [Nat.cast_mul]
    apply (mul_le_mul (top_shift h hl) (powerfl g.alpha) (Nat.cast_nonneg _) (exp_pos _).le).trans
    exact (exp_add _ _).symm.le
  · apply (mul_le_mul hpw h.power (by positivity) (exp_pos _).le).trans
    apply le_trans _ h.floor
    rw [←exp_add,exp_le_exp]
    linarith

end MX76
