import Mother49
import Ready27
open Finset Filter
noncomputable section
namespace MX49
open MX MX19 MX18 MX48
open scoped Classical ContDiff
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
open MX19.Estimate MX19.Estimate.Spec
open Real

def lamp : ContDiffBump (0:ℝ) :=
  ⟨log 10,log 20,log_pos (by norm_num), log_lt_log (by norm_num) (by norm_num)⟩
def lampTest : Test where
  f x := lamp x
  sm := Complex.ofRealCLM.contDiff.comp lamp.contDiff
  cp := lamp.hasCompactSupport.comp_left (show Complex.ofReal 0 = 0 by simp)
def mask (ξ : ℝ) := translate lampTest (log ξ)
def cutoff (ξ y : ℝ) := (mask ξ).f (log y)
theorem log_band {x ξ L : ℝ} (hx : 0 < x) (hξ : 0 < ξ) (hl : 0 < L) :
    |log x-log ξ| ≤ log L ↔ ξ ≤ L*x ∧ x ≤ L*ξ := by
  rw [abs_le,← log_le_log_iff hξ (mul_pos hl hx),← log_le_log_iff hx (mul_pos hl hξ),
      log_mul hl.ne' hx.ne',log_mul hl.ne' hξ.ne']
  constructor <;> intro h <;> constructor <;> linarith
theorem mask_range {ξ x : ℝ} (hξ : 0 < ξ) (hx : x ∈ tsupport (mask ξ).f) :
    ξ ≤ 20*exp x ∧ exp x ≤ 20*ξ := by
  have hl : |x-log ξ| ≤ log 20 := by
    refine (closure_minimal (s:=Function.support (mask ξ).f)
      (t:={u : ℝ | |u-log ξ| ≤ log 20}) ?_ (isClosed_le (by fun_prop) continuous_const)) hx
    intro u hu
    change |u-log ξ| ≤ log 20
    by_contra! h
    apply hu
    change ((lamp (u-log ξ)):ℂ) = 0
    rw [lamp.zero_of_le_dist (by rw [Real.dist_eq,sub_zero]; exact h.le),Complex.ofReal_zero]
  exact (log_band (exp_pos x) hξ (by norm_num : (0:ℝ)<20)).mp (by rwa [log_exp])
theorem fit_real {H : ℕ} {ξ R η : ℝ} (hξ : 0 < ξ) (he : R*ξ^2 = 1)
    (hb : R ≤ (H:ℝ)^16) (h : 80*π*ξ ≤ slack η H) :
    Fit (mask ξ) H η 400 R := by
  refine ⟨nonneg_of_mul_nonneg_left (by rw [he]; norm_num) (by positivity : 0 < ξ^2),hb,?_,?_⟩
  · intro x hx
    have hu := (mask_range hξ hx).1
    rw [neg_mul,exp_neg,two_mul,exp_add,← sq]
    apply le_of_mul_le_mul_right _ (by positivity : 0 < ξ^2)
    rw [mul_assoc (400:ℝ),he,mul_one,inv_mul_le_iff₀ (by positivity)]
    nlinarith [pow_le_pow_left₀ hξ.le hu 2]
  · intro x hx
    nlinarith [mul_le_mul_of_nonneg_left (mask_range hξ hx).2 pi_pos.le]
theorem plateau {ξ y : ℝ} (hξ : 0 < ξ) (hy : 0 < y)
    (h : ξ ≤ 10*y ∧ y ≤ 10*ξ) : cutoff ξ y = 1 := by
  change ((lamp (log y-log ξ)):ℂ) = 1
  rw [lamp.one_of_mem_closedBall,Complex.ofReal_one]
  rw [Metric.mem_closedBall,Real.dist_eq,sub_zero]
  exact (log_band hy hξ (by norm_num : (0:ℝ)<10)).mpr h

def localize {i j : ℕ} (hi : 0 < i) (hj : 0 < j) (q P : ℕ) (hp : 0 < P)
    (k : MX48.Scale) {ξ : ℝ} (hξ : 0 < ξ)
    (h₁ : ξ*(k.n*P) ≤ 2*sqrt ((i:ℝ)*j))
    (h₂ : sqrt ((i:ℝ)*j) ≤ 2*(ξ*(k.n*P))) :
    Localisation q i j (phi k P) (cutoff ξ) where
  E := range (⌈40*((k.n:ℝ)*P)⌉₊+1)
  out := by
    intro c he hc _
    have hg : 40*((k.n:ℝ)*P) < c := (Nat.le_ceil _).trans_lt
      (by rw [mem_range] at he; exact_mod_cast (show ⌈40*((k.n:ℝ)*P)⌉₊ < c by omega))
    constructor
    · by_contra hh
      linarith [(phi_bounds k P hc hp hh).2,show (0:ℝ) ≤ k.n*P by positivity]
    · by_contra hn
      have ha : 0 < arg i j c := by unfold arg; positivity
      have ht := (mask_range (x:=log (arg i j c)) hξ (subset_tsupport _ hn)).1
      rw [exp_log ha,arg,← mul_div_assoc,le_div_iff₀ (by positivity)] at ht
      linarith [mul_lt_mul_of_pos_left hg hξ]
  inside := by
    intro c _ hc _
    by_cases he : (phi k P).f (log c) = 0
    · rw [he,zero_mul]
    obtain ⟨ha,hb⟩ := phi_bounds k P hc hp he
    have ht : 0 < arg i j c := by unfold arg; positivity
    rw [plateau hξ ht,mul_one]
    rw [arg,← mul_div_assoc,le_div_iff₀ (by positivity),div_le_iff₀ (by positivity)]
    constructor
    · linarith [mul_le_mul_of_nonneg_left hb hξ.le]
    · linarith [mul_le_mul_of_nonneg_left ha hξ.le,mul_pos hξ (show (0:ℝ)<c by positivity)]
end MX49
