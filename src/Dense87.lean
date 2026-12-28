import Actual87
open Finset Filter Real
noncomputable section
namespace MX87
open MX
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 15000
variable {n p u v b H X D J d : ℕ} {Z : ℝ}
def smooth87 (Z : ℝ) (n : ℕ) : Prop := ∀ p ∈ n.primeFactors, (p:ℝ) ≤ Z
def dense (Z : ℝ) (n : ℕ) := n.divisors.filter (smooth87 Z)

theorem split87 (hn : 0<n) (Z : ℝ) :
    ∃ u v : ℕ, n=u*v ∧ u.Coprime v ∧ smooth87 Z u ∧ MX48.rough Z v := by
  let S := dense Z n
  have hs : S.Nonempty := ⟨1,mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨one_dvd _,hn.ne'⟩,
    by simp [smooth87]⟩⟩
  let u := S.max' hs
  obtain ⟨hu,su⟩ := mem_filter.mp (show u ∈ dense Z n from max'_mem S hs)
  obtain ⟨v,hv⟩ := (Nat.mem_divisors.mp hu).1
  have vp := Nat.pos_of_ne_zero (right_ne_zero_of_mul (hv.symm.trans_ne hn.ne'))
  have up := Nat.pos_of_ne_zero (left_ne_zero_of_mul (hv.symm.trans_ne hn.ne'))
  have rv : MX48.rough Z v := by
    intro p hp
    obtain ⟨pr,pv,_⟩ := Nat.mem_primeFactors.mp hp
    by_contra! hl
    have h : u*p ∈ S := by
      refine mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hv.symm ▸ (Nat.mul_dvd_mul_left u pv),hn.ne'⟩,?_⟩
      intro r hr
      obtain ⟨rp,rd,_⟩ := Nat.mem_primeFactors.mp hr
      rcases rp.dvd_mul.mp rd with h|h
      · exact su _ (Nat.mem_primeFactors.mpr ⟨rp,h,up.ne'⟩)
      rw [(Nat.prime_dvd_prime_iff_eq rp pr).mp h]
      exact hl
    exact (not_lt_of_ge (le_max' S _ h)) (by
      change u < u*p
      simpa using Nat.mul_lt_mul_of_pos_left pr.one_lt up)
  refine ⟨u,v,hv,?_,su,rv⟩
  by_contra hc
  obtain ⟨p,pr,a,b⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
  exact (rv p (Nat.mem_primeFactors.mpr ⟨pr,b,vp.ne'⟩)).not_ge
    (su p (Nat.mem_primeFactors.mpr ⟨pr,a,up.ne'⟩))

def cutoff (H : ℕ) := exp (10*logScale H/log (logScale H))
def loss87 (H : ℕ) := exp (log (logScale H)/10)

theorem light (a : MX53.Room H) (hn : 0<n) (hu : n ≤ 2*H)
    (hr : MX48.rough (cutoff H) n) : (n.divisors.card:ℝ) ≤ loss87 H := by
  let Ω := ∑ p ∈ n.primeFactors, n.factorization p
  have hp : 0 < cutoff H := exp_pos _
  have h₁ : (cutoff H)^Ω ≤ (n:ℝ) := by
    have he : ∏ p ∈ n.primeFactors, (p:ℝ)^(n.factorization p) = (n:ℝ) := by
      have h := Nat.prod_primeFactors_coe_pow_factorization hn.ne'
      rw [← Finset.prod_attach n.primeFactors (fun p => (p:ℝ)^(n.factorization p))]
      exact_mod_cast h.symm
    apply le_trans _ he.le
    unfold Ω
    rw [←prod_pow_eq_pow_sum]
    apply prod_le_prod (fun p _ => by positivity)
    exact fun p h => pow_le_pow_left₀ hp.le (hr p h).le _
  have h₂ := log_le_log (by positivity) (h₁.trans (by exact_mod_cast hu : (n:ℝ) ≤ 2*(H:ℝ)))
  rw [log_pow,cutoff,log_exp] at h₂
  change (Ω:ℝ)*(10*logScale H/log (logScale H)) ≤ logScale H at h₂
  have ht := a.pos
  have hz := (log_pos (by norm_num : (1:ℝ)<2)).trans_le (MX72.two_log a)
  rw [←mul_div_assoc,div_le_iff₀ hz] at h₂
  have hv : (Ω:ℝ) ≤ log (logScale H)/10 := by
    apply le_of_mul_le_mul_right _ ht
    linarith
  have h₃ : (2:ℝ)^Ω ≤ loss87 H := by
    unfold loss87
    rw [← log_le_log_iff (by positivity) (by positivity),log_exp,log_pow]
    exact (mul_le_of_le_one_right (by positivity) (by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)] : log 2 ≤ 1)).trans hv
  apply le_trans _ h₃
  unfold Ω
  rw [Nat.card_divisors hn.ne',Nat.cast_prod,←prod_pow_eq_pow_sum]
  exact prod_le_prod (fun _ _ => Nat.cast_nonneg _)
    (fun p _ => by exact_mod_cast (show n.factorization p+1 ≤ 2^n.factorization p from Nat.lt_two_pow_self))

theorem dominate (a : MX53.Room H) (hn : 0<n) (hu : n ≤ 2*H) :
    (n.divisors.card:ℝ) ≤ (dense (cutoff H) n).card * loss87 H := by
  obtain ⟨u,v,hv,hc,su,rv⟩ := split87 hn (cutoff H)
  have up := Nat.pos_of_ne_zero (left_ne_zero_of_mul (hv.symm.trans_ne hn.ne'))
  have vp := Nat.pos_of_ne_zero (right_ne_zero_of_mul (hv.symm.trans_ne hn.ne'))
  have h₁ := light a vp ((Nat.le_mul_of_pos_left v up).trans (hv ▸ hu : u*v ≤ 2*H)) rv
  have h₂ : u.divisors ⊆ dense (cutoff H) n := by
    intro d hd
    have hd' := (Nat.mem_divisors.mp hd).1
    refine mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hd'.trans ⟨v,hv⟩,hn.ne'⟩,?_⟩
    intro r hr
    obtain ⟨pr,rd,_⟩ := Nat.mem_primeFactors.mp hr
    exact su r (Nat.mem_primeFactors.mpr ⟨pr,rd.trans hd',up.ne'⟩)
  have he : n.divisors.card = u.divisors.card*v.divisors.card := by rw [hv,hc.card_divisors_mul]
  rw [he,Nat.cast_mul]
  exact mul_le_mul (Nat.cast_le.mpr (card_le_card h₂)) h₁ (by positivity) (by positivity)

end MX87
#print axioms MX87.dominate
