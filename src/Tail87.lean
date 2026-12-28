import Rankin87
import Brun87
import Log76
open Finset Filter Real
noncomputable section
namespace MX87
open MX
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 18000
variable {H X J D b Y N : ℕ} {s C Z : ℝ}

def largeDiv (Z : ℝ) (D m : ℕ) := (dense Z m).filter (D < ·)
theorem all_large (hZ : Z < (Y:ℝ)+1) (hy : 1<Y) (hs : 0 ≤ s) (hu : s ≤ 1/4)
    (hc : s*log Y ≤ C) (N D : ℕ) (hD : 0<D) :
    (∑ m ∈ Icc 1 N, ((largeDiv Z D m).card:ℝ)) ≤
       (N:ℝ) * (exp (-s*log D) * (rcost C*(1+log Y))) := by
  let S := (MX76.smooth Y N).filter (D < ·)
  have he (m : ℕ) (hm : m ∈ Icc 1 N) : largeDiv Z D m ⊆ S.filter (· ∣ m) := by
    intro d hd
    obtain ⟨ha,hb⟩ := mem_filter.mp hd
    obtain ⟨ha,hc'⟩ := mem_filter.mp ha
    have h₁ := Nat.dvd_of_mem_divisors ha
    have h₂ := Nat.pos_of_mem_divisors ha
    have h₃ := mem_Icc.mp hm
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr
      ⟨h₂,(Nat.le_of_dvd h₃.1 h₁).trans h₃.2⟩,?_⟩,hb⟩,h₁⟩
    apply Nat.mem_smoothNumbers'.mpr
    intro p hp hv
    exact_mod_cast (hc' p (Nat.mem_primeFactors.mpr ⟨hp,hv,h₂.ne'⟩)).trans_lt hZ
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (tail hy hs hu hc N D hD) (Nat.cast_nonneg _))
  calc
    _ ≤ ∑ m ∈ Icc 1 N, ∑ d ∈ S, if d ∣ m then (1:ℝ) else 0 := by
      apply sum_le_sum
      intro m hm
      rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one]
      exact Nat.cast_le.mpr (card_le_card (he m hm))
    _ ≤ _ := by
      rw [sum_comm,mul_sum]
      apply sum_le_sum
      intro d hd
      rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one,mul_one_div]
      exact MX76.mult_real (Subset.refl _) (hD.trans (mem_filter.mp hd).2)

theorem two_parts (a : MX53.Room H) (h : b*J < X) (hu : X ≤ 2*H) (D : ℕ) :
    ((X-b*J).divisors.card:ℝ) ≤
      (((shortDiv H X b D J).card:ℝ) + (largeDiv (cutoff H) D (X-b*J)).card)*loss87 H := by
  have l := dominate a (Nat.sub_pos_of_lt h) ((Nat.sub_le X _).trans hu)
  let A := dense (cutoff H) (X-b*J)
  have he : shortDiv H X b D J = A.filter (fun d => ¬D < d) := by
    ext d
    rw [shortDiv,mem_filter,mem_filter,mem_Icc,not_lt]
    constructor
    · exact fun h => ⟨h.2,h.1.2⟩
    exact fun h => ⟨⟨Nat.pos_of_mem_divisors (mem_filter.mp h.1).1,h.2⟩,h.1⟩
  rw [he,add_comm,←Nat.cast_add]
  unfold largeDiv
  rw [card_filter_add_card_filter_not]
  exact l

theorem exponent (h : 1 < logScale H) (D Y : ℕ)
    (hD : logScale H/26 ≤ log D) (hY : (Y:ℝ) ≤ cutoff H) (hy : 1 < Y) :
    let s := 208*log (logScale H)/logScale H
    0 ≤ s ∧ s*log Y ≤ 2080 ∧ exp (-s*log D) ≤ 1/logScale H^8 := by
  intro s
  have hl := log_pos h
  have hp := zero_lt_one.trans h
  have hs : 0 ≤ s := by unfold s;positivity
  refine ⟨hs,?_,?_⟩
  · have he := log_le_log (by positivity) hY
    rw [cutoff,log_exp] at he
    refine (mul_le_mul_of_nonneg_left he hs).trans ?_
    unfold s
    apply le_of_eq
    field_simp
    <;> ring
  · rw [one_div,← log_le_log_iff (exp_pos _) (by positivity),log_exp,log_inv,log_pow]
    push_cast
    have hm := mul_le_mul_of_nonneg_left hD hs
    have he : s*(logScale H/26) = 8*log (logScale H) := by unfold s;field_simp <;> norm_num
    linarith
def D87 (H : ℕ) : ℕ := ⌊(H:ℝ)^(4/100:ℝ)⌋₊
def Y87 (H : ℕ) : ℕ := ⌊cutoff H⌋₊

theorem actual_tail (a : MX53.Room H) (h : MX49.Small H 1) :
    (∑ m ∈ Icc 1 (2*H), ((largeDiv (cutoff H) (D87 H) m).card:ℝ)) ≤
      ((2*H:ℕ):ℝ) * (1/logScale H^8 * (rcost 2080*(1+log (Y87 H)))) := by
  have hp := h.bigR
  have ht := log_pos hp
  have he := h.tiny
  have hf := h.loss
  unfold MX49.ε at he hf
  have hl := a.pos
  have hk : logScale H = log 2 + log H := log_mul (by norm_num) (zero_lt_one.trans hp).ne'
  have h₂ := log_pos (by norm_num : (1:ℝ)<2)
  have h₃ := h₂.trans_le (MX72.two_log a)
  have hx := (log_pos_iff hl.le).mp h₃
  have hd : 0 < D87 H := by
    apply Nat.floor_pos.mpr
    exact one_le_rpow hp.le (by norm_num)
  have hy : 1 < Y87 H := by
    apply Nat.le_floor
    rw [cutoff,←log_le_log_iff (by norm_num) (exp_pos _),log_exp]
    push_cast
    rw [le_div_iff₀ h₃]
    nlinarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have hg : logScale H/26 ≤ log (D87 H) := by
    have hs : (H:ℝ)^(4/100:ℝ) < 2*D87 H := by
      have hr : (H:ℝ)^(4/100:ℝ) < (D87 H:ℝ)+1 := Nat.lt_floor_add_one _
      linarith [show (1:ℝ) ≤ D87 H by exact_mod_cast hd]
    have hz := log_le_log (by have := zero_lt_one.trans hp;positivity) hs.le
    rw [log_rpow (zero_lt_one.trans hp),log_mul (by norm_num) (by positivity)] at hz
    linarith
  obtain ⟨hs,hc,hd'⟩ := exponent hx (D87 H) (Y87 H) hg (Nat.floor_le (exp_pos _).le) hy
  have hu : 208*log (logScale H)/logScale H ≤ 1/4 := (div_le_iff₀ hl).mpr (by linarith)
  refine (all_large (Nat.lt_floor_add_one _) hy hs hu hc _ _ hd).trans ?_
  have hlog := log_pos (by exact_mod_cast hy : (1:ℝ)<Y87 H)
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hd' (by unfold rcost;positivity))
    (by positivity)

end MX87
#print axioms MX87.all_large
#print axioms MX87.two_parts
