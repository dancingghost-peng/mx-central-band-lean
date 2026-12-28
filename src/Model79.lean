import Uniform79
import Width79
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

def model (H X t M N b : ℕ) (Q : Finset ℕ) (f : ℕ → ℝ) :=
  samples H M * unitSum H X N b Q (signQ X t (PrimeBand N b) f)
def centered (H X t M N b : ℕ) (Q : Finset ℕ) (f : ℕ → ℝ) :=
  signed H X t M N b Q f - model H X t M N b Q f

theorem model_price (h : Assum H) (hx : H ≤ X) (hu : X < 2*H)
    (a : Chart H X t M N b Q f) :
    |model H X t M N b Q f| ≤ (H:ℝ)*N/logScale H^(3394:ℝ) := by
  rw [model,abs_mul,abs_of_nonneg (sample_bounds H M).1]
  apply le_trans _ (price_model h.env hu a.window.side)
  exact mul_le_mul_of_nonneg_left
    (subtotal h hx hu a.lo a.endpts.1 a.endpts.2.1 a.window.qs
      (fun q _ => sign_unit X t (PrimeBand N b) f q)) (sample_bounds H M).1

theorem conditional_price (sw : SW) : ∀ᶠ H : ℕ in atTop, ∀ {X t M N b : ℕ}
    {Q : Finset ℕ} {f : ℕ → ℝ}, H ≤ X → X < 2*H → Chart H X t M N b Q f →
      |model H X t M N b Q f| ≤ (H:ℝ)*N/logScale H^(3394:ℝ) := by
  filter_upwards [typical sw] with H h
  exact fun hx hu h' => model_price h hx hu h'

theorem high_cut (hr : MX53.Room H) (N : ℕ) :
    H*N/logScale H^(311:ℝ) + H*N/logScale H^(3394:ℝ) ≤
      (H:ℝ)*N/logScale H^(310:ℝ) := by
  have hp := hr.pos
  have hm : (H:ℝ)*N/logScale H^(3394:ℝ) ≤ H*N/logScale H^(311:ℝ) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity)
      (Real.rpow_le_rpow_of_exponent_le hr.oneL (by norm_num))
  apply (add_le_add le_rfl hm).trans
  rw [←two_mul,show (311:ℝ)=310+1 by norm_num,Real.rpow_add hp,Real.rpow_one,
    ←div_div,←mul_div_assoc,div_le_iff₀ hp,mul_comm]
  exact mul_le_mul_of_nonneg_left (by linarith [hr.large]) (by positivity)

theorem centered_obstruction (B : ℝ) (sw : SW) :
    ∀ᶠ H : ℕ in atTop, ∀ {X t : ℕ} {Q : Finset ℕ},
      H ≤ X → X < 2*H → Q ⊆ MX48.moduli H X B → t ≤ H/2 →
      2 * (H/logScale H^(9/4:ℝ)) < drift H X t Q →
      ∃ M N b f, Chart H X t M N b Q f ∧
        (H:ℝ)*N/logScale H^(311:ℝ) < centered H X t M N b Q f := by
  filter_upwards [MX53.room53,conditional_price sw,obstruction B] with H h hp ho
  intro X t Q hx hu hs ht hd
  obtain ⟨M,N,b,f,hw,he⟩ := ho hx hu hs ht hd
  refine ⟨M,N,b,f,hw,?_⟩
  have hm := (le_abs_self _).trans (hp hx hu hw)
  unfold centered
  linarith only [he,hm,high_cut h N]

end MX79

