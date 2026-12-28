import Origin30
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


namespace Spec
open Set

open scoped Topology

def overlap31 (p l : ℝ) := Real.sqrt p * l / (p+1)
def normal31 (x : ℝ) := (Real.sqrt (1-x^2))⁻¹

theorem prime_gap31 {p l : ℝ} (hp : 2 ≤ p)
    (h : |l| ≤ p^(7/64:ℝ) + (p^(7/64:ℝ))⁻¹) :
    |overlap31 p l| ≤ 97/98 ∧
    |overlap31 p l| ≤ 2*p^(7/64-1/2:ℝ) := by
  let u := Real.sqrt p
  let t := p^(7/64:ℝ)
  have ha : 1 ≤ p := by linarith
  have h₁ : 1 ≤ t := Real.one_le_rpow ha (by norm_num)
  have h₂ : (7/6:ℝ) ≤ p^(1/4:ℝ) := by
    apply le_of_pow_le_pow_left₀ (n:=4) (by decide) (by positivity)
    rw [← Real.rpow_mul_natCast (by positivity)]
    norm_num;linarith
  have b : (7/6:ℝ)*t ≤ u := by
    apply (mul_le_mul_of_nonneg_right h₂ (by positivity : 0 ≤ t)).trans
    unfold u t;rw [← Real.rpow_add (by positivity),Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le ha (by norm_num)
  have ht : t⁻¹ ≤ t := (inv_le_one_of_one_le₀ h₁).trans h₁
  have hh : u^2 = p := Real.sq_sqrt (by positivity)
  have hb : u/7*u/7 ≤ (u-t)*(u-t⁻¹) := by
    rw [mul_div_assoc,← mul_div_assoc]
    have hn : 0 ≤ u := Real.sqrt_nonneg _
    have e : u/7 ≤ u-t := by linarith
    have e' : u/7 ≤ u-t⁻¹ := by linarith
    rw [mul_div_assoc]
    gcongr;linarith
  have et : t*t⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
  rw [overlap31,abs_div,abs_mul,abs_of_nonneg (Real.sqrt_nonneg p),abs_of_pos (by positivity : 0 < p+1)]
  have hm := mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg p)
  change u * |l| ≤ u*(t+t⁻¹) at hm
  constructor
  · rw [div_le_iff₀ (by positivity : 0 < p+1)]
    change u * |l| ≤ _
    nlinarith only [hp,hm,hb,hh,et]
  · rw [Real.rpow_sub (by positivity),← Real.sqrt_eq_rpow]
    change u*|l|/(p+1) ≤ 2*(t/u)
    have hu : 0 < u := by unfold u;positivity
    rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) hu]
    calc
      _ ≤ u*(2*t)*u := by gcongr;linarith [mul_le_mul_of_nonneg_left ht hu.le]
      _ = 2*t*p := by rw [← hh];ring
      _ ≤ _ := by gcongr;linarith

theorem normal31_bound {x : ℝ} (h : |x| ≤ 97/98) :
    0 < 1-x^2 ∧ 0 < normal31 x ∧ normal31 x ≤ 16 ∧ (normal31 x)^2*(1-x^2) = 1 := by
  have hp : (1/16:ℝ)^2 ≤ 1-x^2 := by nlinarith [sq_abs x,abs_nonneg x]
  have he : 0 < 1-x^2 := by linarith
  have hr := Real.sqrt_pos.mpr he
  unfold normal31
  refine ⟨he,by positivity,?_,?_⟩
  · rw [inv_le_iff_one_le_mul₀ hr]
    linarith [Real.le_sqrt_of_sq_le hp]
  · rw [inv_pow,Real.sq_sqrt he.le,inv_mul_cancel₀ he.ne']

def Tau31 (ε K : ℝ) : Prop :=
  ∀ n : ℕ, 0 < n → (n.divisors.card:ℝ)^5 ≤ price K ε n

theorem tau31_exists {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ K : ℝ, C ≤ K → Tau31 ε K := by
  have ha : 0 < allowance ε/5 := by unfold allowance;positivity
  obtain ⟨n,hn⟩ := (eventually_atTop.1 (small_divisors ha 1))
  let C := max 1 (((n:ℝ)+1)^5)
  refine ⟨C,le_max_left ..,?_⟩
  intro K hK m hm
  have h : 1 ≤ K := (le_max_left ..).trans hK
  have hu : (1:ℝ) ≤ m := by exact_mod_cast hm
  rw [price]
  rcases le_total n m with a|a
  · apply le_trans (pow_le_pow_left₀ (by positivity) (hn m a m (by simp)) 5)
    rw [← Real.rpow_mul_natCast (by positivity),show allowance ε/5*↑(5:ℕ) = allowance ε by push_cast;ring]
    exact le_mul_of_one_le_left (by positivity) h
  · have ht : m.divisors ⊆ range (n+1) := by
      intro d hd
      exact mem_range.mpr (Nat.lt_succ_of_le ((Nat.le_of_dvd hm (Nat.dvd_of_mem_divisors hd)).trans a))
    have hu' : (m.divisors.card:ℝ) ≤ n+1 := by exact_mod_cast (Finset.card_le_card ht).trans_eq (card_range _)
    exact (pow_le_pow_left₀ (by positivity) hu' 5).trans
      (((le_max_right ..).trans hK).trans (le_mul_of_one_le_right (by linarith)
        (Real.one_le_rpow hu (by linarith))))

def unram31 (p : ℕ) (l : ℝ) :=
  ∃ a b : ℂ, a*b = 1 ∧ a+b = l ∧ ‖a‖ ≤ (p:ℝ)^(7/64:ℝ) ∧ ‖b‖ ≤ (p:ℝ)^(7/64:ℝ)

theorem sat31 {p : ℕ} (hp : p.Prime) {l : ℝ} (h : unram31 p l) :
    |l| ≤ (p:ℝ)^(7/64:ℝ)+((p:ℝ)^(7/64:ℝ))⁻¹ := by
  obtain ⟨a,b,hab,he,ha,hb⟩ := h
  let t := (p:ℝ)^(7/64:ℝ)
  have hpos := hp.pos
  have ht : 0 < t := by unfold t;positivity
  have hu : ‖a‖*‖b‖ = 1 := by rw [← norm_mul,hab,norm_one]
  have hl : |l| ≤ ‖a‖+‖b‖ := by simpa [he] using (norm_add_le a b)
  apply hl.trans
  change _ ≤ t + t⁻¹
  field_simp
  nlinarith [mul_nonneg (sub_nonneg.mpr ha : 0 ≤ t-‖a‖) (sub_nonneg.mpr hb : 0 ≤ t-‖b‖)]

def corr31 (L : ℕ → ℝ) (p : ℕ) := overlap31 p (L p)

def xi31 (L : ℕ → ℝ) (M d : ℕ) : ℝ :=
  (∏ p ∈ M.primeFactors, normal31 (corr31 L p)) *
  ∏ p ∈ (M/d).primeFactors, -corr31 L p

def Good31 (M : ℕ) (L : ℕ → ℝ) := ∀ p ∈ M.primeFactors, unram31 p (L p)

theorem gap31 {L : ℕ → ℝ} {M p : ℕ} (h : Good31 M L) (hp : p ∈ M.primeFactors) :
    |corr31 L p| ≤ 97/98 ∧ |corr31 L p| ≤ 2*(p:ℝ)^(7/64-1/2:ℝ) :=
  prime_gap31 (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le)
    (sat31 (Nat.prime_of_mem_primeFactors hp) (h p hp))

end Spec

end Estimate
end MX19
