import Paid77
open Finset Filter
noncomputable section
namespace MX77
open MX MX19 MX19.Estimate MX19.Estimate.Spec
open MX48 (tile low high Ax oriented Perm moduli bands band)
open MX55 (active55 size)
open MX72 (keep D Central)
open Real
open scoped FourierTransform Classical ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 20000
variable {H d X M N k j U p r t n m l u q v Y R Z w y z W : ℕ}
variable {e : Ax} {x : Four} {B : ℝ} {P Q : Finset ℕ}

open MX76 (Suitable a0 b0 c0 s0 k0 slack76 guard grow76 Env environs exceed powergap choose76)
def gain : ℝ := 1/100000000
def breadth (H : ℕ) := logScale H ^ gain

theorem wide : Tendsto breadth atTop atTop :=
  (tendsto_rpow_atTop (by norm_num [gain] : 0 < gain)).comp grow76

theorem major (h : MX53.Room H) (ha : 600 ≤ breadth H)
    (hb : log (logScale H) ≤ breadth H)
    (hc : 20 * logScale H^(gain+gain) ≤ logScale H^slack76) {x : ℝ}
    (hx : |x| ≤ 2*breadth H) : MX65.bill H x ≤ logScale H^slack76 := by
  rw [MX65.bill,abs_mul,abs_of_nonneg (log_nonneg h.oneL)]
  have hl := mul_le_mul hx hb (log_nonneg h.oneL) (by linarith)
  have he : 0 < log 2 := log_pos (by norm_num)
  have hd : 2*(|x| * log (logScale H))/log 2 ≤ 8*(breadth H*breadth H) := by
    rw [div_le_iff₀ he]
    linarith [mul_le_mul_of_nonneg_left (by linarith [log_two_gt_d9] : (1:ℝ)/2 ≤ log 2)
      (by nlinarith : 0 ≤ breadth H*breadth H)]
  rw [Real.rpow_add h.pos] at hc
  change 20*(breadth H*breadth H) ≤ _ at hc
  nlinarith

theorem expanded : ∀ᶠ H : ℕ in atTop,
    Env H (breadth H) ∧ Suitable (logScale H) (breadth H) (s0 (logScale H))
      (a0 (logScale H)) (b0 (logScale H)) (c0 (logScale H)) (k0 (logScale H)) := by
  filter_upwards [environs 0,choose76 0,wide.eventually (eventually_ge_atTop 600),
    grow76.eventually (exceed (by norm_num [gain] : 0 < gain) 1),
    grow76.eventually (powergap (by norm_num [gain,slack76] : gain+gain < slack76) 20),
    grow76.eventually (powergap (by norm_num [gain] : gain+gain < (1/1000000:ℝ)) 20)]
    with H e g ha hb hc hd
  rw [one_mul] at hb
  have hp : 0 ≤ breadth H := by linarith
  refine ⟨⟨e.room,e.llog,e.const,major e.room ha hb hc ?_,major e.room ha hb hc ?_,e.tiny,e.trunc⟩,
    g.large,?_,g.sa,g.ab,g.bc,g.cap,g.alpha,g.beta⟩
  · rw [abs_of_nonneg hp,abs_of_nonneg (by linarith : 0 ≤ breadth H+430)]
    linarith
  · rw [abs_of_nonneg hp];linarith
  rw [Real.rpow_add e.room.pos] at hd
  change 20*(breadth H*breadth H) ≤ s0 (logScale H) at hd
  change log (logScale H) ≤ breadth H at hb
  unfold MX76.guard
  rw [abs_of_nonneg hp]
  apply le_trans _ hd
  have he := g.large
  nlinarith [mul_le_mul (show breadth H+600 ≤ 2*breadth H by linarith) hb
    (log_nonneg e.room.oneL) (by linarith)]

theorem single_iff (H : ℕ) (B C : ℝ) (e : Ax) :
    e ∈ MX72.singleTags H B ↔ e ∈ MX72.singleTags H C := by
  have step (b c : ℝ) (h : e ∈ MX72.singleTags H b) : e ∈ MX72.singleTags H c := by
    obtain ⟨hm,hf⟩ := mem_filter.mp h
    obtain ⟨hm,hn⟩ := mem_filter.mp hm
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨hm,?_⟩,hf⟩
    rintro (h|⟨σ,x,hx,hr,_⟩)
    · exact hn (.inl h)
    exact hf ⟨σ,x,hx,hr⟩
  exact ⟨step _ _,step _ _⟩

end MX77
