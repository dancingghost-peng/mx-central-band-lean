import Mass89
open Finset Filter Real
noncomputable section
namespace MX89
open MX MX19 MX48 MX53
open scoped Classical Topology
set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 16000
variable {H X q t l n d m p v i j r k N : ℕ} {Q S : Finset ℕ} {B Z : ℝ}

open MX76 (fl smallfl bigfl largefl)
def V (H : ℕ) := logScale H ^ (1/2:ℝ)
def Zed (H : ℕ) := exp (V H)
def D0 (H : ℕ) := fl (log H/100)
def T (H : ℕ) := logScale H^80
def Y (H : ℕ) := fl (V H)
structure Scale (H : ℕ) : Prop where
  room : Room H
  vs : V H * V H = logScale H
  big : 100 ≤ V H
  lo : 1000000*log (logScale H) ≤ V H
  ly : Zed H ≤ cut H
  low : (MX77.y0 H:ℝ) ≤ Zed H
  huge : T H ≤ Zed H
  th : 2 ≤ T H
  thH : T H ≤ (H:ℝ)
  dt : 1 < D0 H
  dd : 1/ (V H)*log (D0 H) ≥ 2100*log (logScale H)

theorem scale : ∀ᶠ H : ℕ in atTop, Scale H := by
  filter_upwards [room53,MX76.grow76.eventually (MX76.exceed (by norm_num : (0:ℝ)<1/2) 1000000),
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/2)).comp MX76.grow76).eventually
      (eventually_ge_atTop 100)] with H a h w
  let L := logScale H
  change 1000000*log L ≤ V H at h
  change 100 ≤ V H at w
  have hl : 0<L := a.pos
  have hw : 0 < V H := by linarith
  have hh := a.big
  have hp : 0 < (H:ℝ) := by positivity
  have he : V H * V H = L := by
    rw [V,←rpow_add a.pos,show (1:ℝ)/2+1/2=1 by norm_num,rpow_one]
  have hu : L ≤ 2*log H := by
    unfold L logScale
    rw [log_mul (by norm_num) hp.ne']
    linarith [log_le_log (by norm_num : (0:ℝ)<2) (by exact_mod_cast hh : (2:ℝ)≤H)]
  have ht : 100*V H ≤ L := by nlinarith
  have hb : 2 ≤ log H/100 := by linarith
  have hv : Zed H ≤ cut H := by
    rw [Zed,cut,Real.rpow_def_of_pos hp,exp_le_exp];linarith
  have hm : T H ≤ Zed H := by
    unfold T Zed
    apply (log_le_log_iff (by positivity) (exp_pos _)).mp
    rw [log_exp,log_pow];push_cast;change 80*log L ≤ _;linarith
  have hd : (log H/100) -1 ≤ log (D0 H) := by
    simpa [D0] using log_le_log (exp_pos (log H/100-1)) (largefl (by linarith : 0 ≤ log H/100))
  refine ⟨a,he,w,h,hv,?_,hm,?_,?_,(bigfl hb).1,?_⟩
  · exact (smallfl _).trans (exp_le_exp.mpr (rpow_le_rpow_of_exponent_le a.oneL
      (by norm_num [MX77.lower])))
  · exact (show (2:ℝ) ≤ L by linarith).trans (le_self_pow₀ a.oneL (by decide : (80:ℕ) ≠ 0))
  · exact hm.trans (hv.trans (rpow_le_self_of_one_le (by exact_mod_cast (show 1 ≤ H by omega) : (1:ℝ) ≤ H) (by norm_num)))
  · rw [one_div,inv_mul_eq_div,ge_iff_le,le_div_iff₀ hw]
    have hc := mul_le_mul_of_nonneg_right h hw.le
    linarith

theorem d_eq (a : Scale H) : D0 H = ⌊(H:ℝ)^(1/100:ℝ)⌋₊ := by
  have := a.room.big
  rw [D0,fl,Real.rpow_def_of_pos (by positivity : 0<(H:ℝ)),mul_one_div]

def tailSet (H : ℕ) := (Icc 1 (H/2)).filter fun n => (MX87.largeDiv (Zed H) (D0 H) n).Nonempty

theorem tail_count (a : Scale H) :
    ((tailSet H).card:ℝ) * logScale H^2088 ≤ (2*MX87.rcost 1)*H := by
  have w := a.big
  have hp : 0 < V H := by linarith
  have hp' := a.room.pos
  have hy : 1 < Y H := (bigfl (show 2 ≤ V H by linarith)).1
  have hz : Zed H < (Y H:ℝ)+1 := Nat.lt_floor_add_one _
  have hh : log (Y H) ≤ V H := by
    simpa [Y] using log_le_log (by positivity : (0:ℝ)<Y H) (smallfl (V H))
  have hb : 1 / V H * log (Y H) ≤ 1 := by
    rw [one_div,inv_mul_eq_div,div_le_iff₀ hp,one_mul];exact hh
  have hd := MX87.all_large hz hy (by positivity : (0:ℝ)≤1/V H)
    (by rw [div_le_div_iff₀ hp (by norm_num : (0:ℝ)<4)];linarith : 1/V H ≤ 1/4) hb
    H (D0 H) (Nat.zero_lt_one.trans a.dt)
  have hs : tailSet H ⊆ Icc 1 H :=
    (filter_subset _ _).trans (Icc_subset_Icc le_rfl (Nat.div_le_self ..))
  have hc : ((tailSet H).card:ℝ) ≤ ∑ m ∈ Icc 1 H, ((MX87.largeDiv (Zed H) (D0 H) m).card:ℝ) := by
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => Nat.cast_nonneg _))
    exact le_trans (show ((tailSet H).card:ℝ) ≤ ∑ _n ∈ tailSet H, (1:ℝ) by simp)
      (sum_le_sum fun n hn => by exact_mod_cast (card_pos.mpr (mem_filter.mp hn).2 : 0 < (MX87.largeDiv (Zed H) (D0 H) n).card))
  have h1 : exp (-(1 / V H)*log (D0 H)) * (logScale H^2088 * logScale H) ≤ 1 := by
    rw [←pow_succ,neg_mul,exp_neg,inv_mul_le_iff₀ (exp_pos _),mul_one]
    apply (log_le_log_iff (by positivity) (exp_pos _)).mp
    rw [log_pow,log_exp];push_cast
    linarith [a.dd, log_nonneg a.room.oneL]
  have h2 : 1+log (Y H) ≤ 2*logScale H := by nlinarith [a.vs]
  have h3 : 0 ≤ MX87.rcost 1 := by unfold MX87.rcost;positivity
  refine (mul_le_mul_of_nonneg_right (hc.trans hd) (by positivity : 0 ≤ logScale H^2088)).trans ?_
  calc
    _ ≤ (H:ℝ)*(exp (-(1/V H)*log (D0 H))*(MX87.rcost 1*(2*logScale H))) * logScale H^2088 := by gcongr
    _ = (2*MX87.rcost 1)*H * (exp (-(1/V H)*log (D0 H)) * (logScale H^2088 * logScale H)) := by ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) h1
end MX89
