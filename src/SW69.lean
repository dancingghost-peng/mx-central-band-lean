import Split69
import Exit65
open Finset Filter
noncomputable section
namespace MX69
open MX MX66G MX66J
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000
open DirichletCharacter
open MX54 (Ch prim LS)

open Real

/-- Fixed exponents. No X, H, short intervals, products, exceptional moduli or twists. -/
def SiegelWalfisz : Prop := ∀ᶠ u : ℕ in atTop,
  ∀ d : ℕ, 2 ≤ d → (d:ℝ) ≤ log u^4001 →
    ∃ b : ℝ, ∀ r : ZMod d, IsUnit r →
      |(count u r:ℝ) - b| ≤ (u:ℝ)/(2*(log u^4001)^2)

def WideAP (H : ℕ) := ∀ d : ℕ, 2 ≤ d → (d:ℝ) ≤ limit H →
  ∀ u : ℕ, MX48.cut H / 2 ≤ (u:ℝ) → u ≤ 25*H →
    ∃ b : ℝ, ∀ r : ZMod d, IsUnit r →
      |(count u r:ℝ) - b| ≤ (u:ℝ)/(2*limit H^2)

theorem scale_up (sw : SiegelWalfisz) : ∀ᶠ H in atTop, WideAP H := by
  have hi := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/10)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hu := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  obtain ⟨U,hh⟩ := eventually_atTop.1 (sw.and (hu.eventually (eventually_ge_atTop (10^4000))))
  filter_upwards [hi.eventually (eventually_ge_atTop (U:ℝ)),
    MX66.grow (show (1/10:ℝ)<13/100 by norm_num) 2 0, eventually_ge_atTop (2:ℕ)] with H h g ht
  intro d hd hd' u he _
  have hp : 1 < (H:ℝ) := by exact_mod_cast ht
  have hl := log_pos hp
  have ha : (H:ℝ)^(1/10:ℝ) ≤ u := by
    simp only [pow_zero,mul_one] at g
    exact ((le_div_iff₀ (by norm_num : (0:ℝ)<2)).mpr ((mul_comm _ _).le.trans g)).trans he
  obtain ⟨sw',hlog⟩ := hh u (Nat.cast_le (α:=ℝ) |>.mp (le_trans h ha))
  change (10:ℝ)^4000 ≤ Real.log u at hlog
  have hq := log_le_log (by positivity : (0:ℝ)<(H:ℝ)^(1/10:ℝ)) ha
  rw [log_rpow (by linarith : (0:ℝ)<H)] at hq
  have ht' : 0 < log u := by linarith only [hl,hq]
  have he' : limit H ≤ log u^4001 := by
    unfold limit
    apply (pow_le_pow_left₀ hl.le (show log H ≤ 10*log u by linarith only [hq]) 4000).trans
    rw [mul_pow,show 4001=4000+1 by decide,pow_succ' (log u) 4000]
    exact mul_le_mul_of_nonneg_right hlog (by positivity)
  obtain ⟨b,hb⟩ := sw' d hd (hd'.trans he')
  refine ⟨b,fun r hr => (hb r hr).trans ?_⟩
  have hp' : 0 < limit H := pow_pos hl _
  exact div_le_div_of_nonneg_left (Nat.cast_nonneg u) (mul_pos (two_pos (α:=ℝ)) (pow_pos hp' 2))
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp'.le he' 2) (two_pos (α:=ℝ)).le)

theorem localAP (sw : SiegelWalfisz) : ∀ᶠ H in atTop, AP H := by
  filter_upwards [scale_up sw] with H h
  exact fun d hd hd' u hu hu' => h d hd hd' u hu (by omega)

variable {H d l u : ℕ}

theorem all_prefix (a : WideAP H) (hp : 0 < limit H)
    (hd : 2 ≤ d) (hu : (d:ℝ) ≤ limit H) {χ : Ch d} (hc : χ ∈ prim d)
    (hl : MX48.cut H / 2 ≤ (u:ℝ)) (ht : u ≤ 25*H) :
    ‖∑ p ∈ initial u, χ p‖ ≤ (u:ℝ)/(2*limit H) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨b,hb⟩ := a d hd hu u hl ht
  have hne : χ ≠ 1 := by
    intro he
    have hg : χ.conductor = d := (mem_filter.mp hc).2
    have := χ.eq_one_iff_conductor_eq_one.mp he
    omega
  have eq : ∑ p ∈ initial u, χ p = ∑ r : ZMod d, (((count u r:ℝ)-b:ℝ):ℂ) * χ r := by
    simp only [Complex.ofReal_sub, Complex.ofReal_natCast,sub_mul,sum_sub_distrib,←mul_sum,
      MulChar.sum_eq_zero_of_ne_one hne,mul_zero,sub_zero]
    rw [←sum_fiberwise_of_maps_to (s:=initial u) (t:=univ) (g:=fun p : ℕ => (p:ZMod d))
      (fun _ _ => mem_univ _) (fun p => χ (p:ZMod d))]
    apply sum_congr rfl
    intro r _
    rw [count,←nsmul_eq_mul,←sum_const]
    exact sum_congr rfl fun p h => congrArg χ (mem_filter.mp h).2
  rw [eq]
  apply (norm_sum_le _ _).trans
  apply (sum_le_sum (g:=fun _ => (u:ℝ)/(2*limit H^2)) ?_).trans
  · rw [sum_const,nsmul_eq_mul,card_univ,ZMod.card]
    calc
      _ ≤ limit H * ((u:ℝ)/(2*limit H^2)) :=
        mul_le_mul_of_nonneg_right hu (by positivity)
      _ = _ := by field_simp
  intro r _
  by_cases h : IsUnit r
  · rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (abs_nonneg _) (χ.norm_le_one r)).trans (hb r h)
  rw [χ.map_nonunit h,mul_zero,norm_zero]
  positivity

theorem all_interval (a : WideAP H) (hp : 0 < limit H)
    (hd : 2 ≤ d) (hu : (d:ℝ) ≤ limit H) {χ : Ch d} (hc : χ ∈ prim d)
    (hl : MX48.cut H < (l:ℝ)) (hl₂ : 2 ≤ l) (hlu : l ≤ u) (ht : u ≤ 25*H) :
    ‖∑ p ∈ (Icc l u).filter Nat.Prime, χ p‖ ≤ (u:ℝ)/(limit H) := by
  have hL : MX48.cut H/2 ≤ ((l-1:ℕ):ℝ) := by
    have hh : (2:ℝ) ≤ l := by exact_mod_cast hl₂
    rw [Nat.cast_sub (by omega : 1 ≤ l),Nat.cast_one]
    linarith
  have hU : ((l-1:ℕ):ℝ) ≤ u := by exact_mod_cast (show l-1 ≤ u by omega)
  let J := (Icc l u).filter Nat.Prime
  have h : initial u = J ∪ initial (l-1) := by
    ext x
    simp only [initial,J,mem_filter,mem_range,mem_union,mem_Icc]
    by_cases hx : x.Prime <;> simp [hx]
    omega
  have hj : Disjoint J (initial (l-1)) := by
    rw [disjoint_left]
    intro x hx ha
    have := (mem_Icc.mp (mem_filter.mp hx).1).1
    have := mem_range.mp (mem_filter.mp ha).1
    omega
  have ht₁ := all_prefix a hp hd hu hc (hL.trans hU) ht
  have ht₂ := all_prefix a hp hd hu hc hL (by omega)
  rw [h,sum_union hj] at ht₁
  change ‖∑ p ∈ J, χ p‖ ≤ _
  have he := norm_sub_le ((∑ p ∈ J, χ p) + ∑ p ∈ initial (l-1), χ p)
    (∑ p ∈ initial (l-1), χ p)
  rw [add_sub_cancel_right] at he
  apply (he.trans (add_le_add ht₁ ht₂)).trans
  field_simp
  linarith

theorem old_intervals (sw : SiegelWalfisz) : MX54.PrimeIntervals := by
  filter_upwards [scale_up sw,
    (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually
      (eventually_ge_atTop 2),eventually_ge_atTop (2:ℕ)] with H a h he
  intro d hd hd' χ hc l u hl hlu ht
  change 2 ≤ log H at h
  have hp : 1 < (H:ℝ) := by exact_mod_cast he
  have h₁ : 1 ≤ log H := by linarith
  have h₂ : logScale H ≤ log H^2 := by
    have ha : 2*(H:ℝ) ≤ (H:ℝ)^2 := by nlinarith [show (2:ℝ) ≤ H by exact_mod_cast he]
    have hb := log_le_log (by positivity) ha
    rw [log_pow] at hb
    norm_num only [Nat.cast_ofNat] at hb
    unfold logScale
    nlinarith
  have h₃ : 0 < logScale H := log_pos (by linarith)
  have hh (n : ℕ) (hn : 2*n ≤ 4000) : logScale H^n ≤ limit H := by
    apply (pow_le_pow_left₀ h₃.le h₂ n).trans
    rw [←pow_mul]
    exact pow_le_pow_right₀ h₁ hn
  have hl' : 2 ≤ l := by
    have h₄ : (1:ℝ) ≤ MX48.cut H := one_le_rpow hp.le (by norm_num : (0:ℝ)≤13/100)
    exact_mod_cast h₄.trans_lt hl
  have hy : 0 < limit H := pow_pos (log_pos hp) _
  exact (all_interval a hy hd (hd'.trans (hh 400 (by decide))) hc hl hl' hlu ht).trans
    (div_le_div_of_nonneg_left (by positivity) (by positivity) (hh 405 (by decide)))
end MX69
