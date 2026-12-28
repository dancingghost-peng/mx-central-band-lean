import Central
open Finset
noncomputable section
namespace MX48
open MX
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

open ArithmeticFunction
abbrev AF := ArithmeticFunction ℝ
def rough (z : ℝ) (n : ℕ) := ∀ p ∈ n.primeFactors, z < (p:ℝ)
def keep (z : ℝ) (f : AF) : AF := ⟨fun n => if rough z n then f n else 0, by simp⟩
def D (f : AF) : AF := ⟨fun n => Real.log n * f n, by simp⟩
def F (z : ℝ) : AF := ⟨fun n => if 1 < n ∧ rough z n then 1 else 0, by simp⟩
def A (z : ℝ) := keep z vonMangoldt
theorem keep_mul (z : ℝ) (f g : AF) : keep z (f*g) = keep z f * keep z g := by
  ext n
  change (if rough z n then (f*g) n else 0) = _
  rw [mul_apply, mul_apply, show (if rough z n then ∑ x ∈ n.divisorsAntidiagonal, f x.1 * g x.2 else 0) = ∑ x ∈ n.divisorsAntidiagonal, if rough z n then f x.1 * g x.2 else 0 by split <;> simp_all]
  apply sum_congr rfl
  intro x hx
  obtain ⟨he,hp⟩ := Nat.mem_divisorsAntidiagonal.mp hx
  subst n
  obtain ⟨ha,hb⟩ := mul_ne_zero_iff.mp hp
  have h : rough z (x.1*x.2) ↔ rough z x.1 ∧ rough z x.2 := by
    simp only [rough,Nat.primeFactors_mul ha hb,Finset.forall_mem_union]
  change _ = (if rough z x.1 then f x.1 else 0)*(if rough z x.2 then g x.2 else 0)
  by_cases hi : rough z x.1 <;> by_cases hj : rough z x.2 <;> simp [h,hi,hj]
theorem Dmul (f g : AF) : D (f*g) = D f * g + f * D g := by
  ext n
  change Real.log n * (f*g) n = _
  rw [mul_apply,ArithmeticFunction.add_apply,mul_apply,mul_apply,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro x hx
  obtain ⟨he,hp⟩ := Nat.mem_divisorsAntidiagonal.mp hx
  subst n
  obtain ⟨ha,hb⟩ := mul_ne_zero_iff.mp hp
  change _ = Real.log x.1 * f x.1 * g x.2 + f x.1 * (Real.log x.2 * g x.2)
  rw [Nat.cast_mul,Real.log_mul (by positivity) (by positivity)]
  ring
theorem DF (z : ℝ) : D (F z) = A z * (1+F z) := by
  have h : 1 + F z = keep z (zeta : AF) := by
    ext n
    rw [ArithmeticFunction.add_apply,one_apply]
    by_cases h0 : n = 0
    · subst n; simp
    by_cases h1 : n = 1
    · subst n; simp [keep,F,rough, Nat.not_prime_one,zeta_apply]
    have h2 : 1 < n := by omega
    simp [keep,F,h1,h2,h0,zeta_apply]
  rw [h,A,← keep_mul,vonMangoldt_mul_zeta]
  ext n
  by_cases h1 : 1 < n
  · simp [D,F,keep,h1, ArithmeticFunction.log_apply, mul_ite]
  have : n ≤ 1 := by omega
  rcases (show n = 0 ∨ n = 1 by omega) with h|h <;> subst n <;> simp [D,F,keep, ArithmeticFunction.log_apply]
theorem Dpow (z : ℝ) (k : ℕ) :
    D (F z ^ (k+1)) = (k+1:ℕ) • (A z * (F z^k + F z^(k+1))) := by
  induction k with
  | zero => simp [DF]
  | succ k ih =>
    rw [pow_succ (F z) (k+1), Dmul, ih, DF, nsmul_eq_mul,nsmul_eq_mul]
    push_cast
    ring

theorem gap (z : ℝ) (n : ℕ) (h : F z n ≠ 0) : z < n := by
  have hh : 1 < n ∧ rough z n := by by_contra hf; simp [F,hf] at h
  have hd := Nat.minFac_dvd n
  exact (hh.2 n.minFac (Nat.mem_primeFactors.mpr
    ⟨Nat.minFac_prime (by omega),hd,by omega⟩)).trans_le
    (by exact_mod_cast Nat.le_of_dvd (by omega) hd)
theorem lower_mul {z w : ℝ} {f g : AF}
    (hz : 0 ≤ z) (hw : 0 ≤ w)
    (hf : ∀ n, f n ≠ 0 → z < n) (hg : ∀ n, g n ≠ 0 → w < n)
    (n : ℕ) (h : (f*g) n ≠ 0) : z*w < n := by
  rw [mul_apply] at h
  obtain ⟨p,hp,he⟩ := exists_ne_zero_of_sum_ne_zero h
  obtain ⟨ha,hb⟩ := mul_ne_zero_iff.mp he
  rw [← (Nat.mem_divisorsAntidiagonal.mp hp).1,Nat.cast_mul]
  exact (mul_le_mul_of_nonneg_right (hf _ ha).le hw).trans_lt (mul_lt_mul_of_pos_left (hg _ hb) (hz.trans_lt (hf _ ha)))
theorem no_tail {H n : ℕ} (hH : 1 ≤ H) (hn : n ≤ H) :
    let z := (H:ℝ)^(13/100:ℝ)
    (A z * F z ^ 7) n = 0 := by
  intro z
  have hz : 0 ≤ z := by unfold z; positivity
  have hp : ∀ k : ℕ, ∀ m, (A z * F z ^ k) m ≠ 0 → z^(k+1) < m := by
    intro k
    induction k with
    | zero =>
      simp only [pow_zero,mul_one,zero_add,pow_one]
      intro m hm
      apply gap z
      by_cases he : 1 < m
      · have hr : rough z m := by by_contra h; simp [A,keep,h] at hm
        simp [F,he,hr]
      rcases (show m = 0 ∨ m = 1 by omega) with r|r <;> subst m <;> simp [A,keep] at hm
    | succ k ih =>
      rw [pow_succ (F z),← mul_assoc,pow_succ z (k+1)]
      exact lower_mul (by positivity) hz ih (gap z)
  by_contra h
  have h₁ : 1 ≤ (H:ℝ) := by exact_mod_cast hH
  have h₂ : (H:ℝ) ≤ z^(7+1:ℕ) := by
    unfold z
    rw [← Real.rpow_mul_natCast (by positivity)]
    exact Real.self_le_rpow_of_one_le h₁ (by norm_num)
  exact (not_lt.mpr ((show (n:ℝ) ≤ H by exact_mod_cast hn).trans h₂)) (hp 7 n h)

def cut (H : ℕ) := (H:ℝ)^(13/100:ℝ)
def power (H k n : ℕ) : ℝ := (F (cut H)^k) n / (k:ℝ)
def poly (H n : ℕ) : ℝ := power H 1 n - power H 2 n + power H 3 n -
  power H 4 n + power H 5 n - power H 6 n + power H 7 n
theorem act (a : AF) (k n : ℕ) : (k • a) n = (k:ℝ) * a n := by
  induction k with
  | zero => simp
  | succ k ih => rw [succ_nsmul,ArithmeticFunction.add_apply,ih]; push_cast; ring
def rest (H k n : ℕ) : ℝ := (A (cut H) * F (cut H)^k) n
theorem step (H k n : ℕ) : Real.log n * power H (k+1) n =
    rest H k n + rest H (k+1) n := by
  have h := Dpow (cut H) k
  rw [mul_add] at h
  have he := congrArg (fun f : AF => f n) h
  rw [act,ArithmeticFunction.add_apply] at he
  unfold power rest
  rw [← mul_div_assoc,show Real.log n * (F (cut H) ^ (k+1)) n = _ from he]
  field_simp
theorem logarithm {H n : ℕ} (hH : 1 ≤ H) (hn : n ≤ H) :
    Real.log n * poly H n = A (cut H) n := by
  have h0 : rest H 0 n = A (cut H) n := by simp [rest]
  have h7 : rest H 7 n = 0 := no_tail hH hn
  unfold poly
  simp only [mul_add,mul_sub]
  linarith only [step H 0 n,step H 1 n,step H 2 n,step H 3 n,
    step H 4 n,step H 5 n,step H 6 n,h0,h7]
theorem prime_power {H p k : ℕ} (hp : p.Prime) (hk : 0 < k) (hn : p^k ≤ H)
    (hr : cut H < p) : poly H (p^k) = 1/(k:ℝ) := by
  have ht : 1 < p^k := one_lt_pow₀ hp.one_lt hk.ne'
  have hlog := logarithm (show 1 ≤ H by omega) hn
  have hpp : IsPrimePow (p^k) := ⟨p,k,hp.prime,hk,rfl⟩
  have hr' : rough (cut H) (p^k) := by
    unfold rough
    rw [Nat.primeFactors_pow p hk.ne',hp.primeFactors]
    simpa using hr
  have ha : A (cut H) (p^k) = Real.log p := by
    change (if rough (cut H) (p^k) then vonMangoldt (p^k) else 0) = _
    rw [if_pos hr',vonMangoldt_apply,if_pos hpp,hp.pow_minFac hk.ne']
  rw [ha,Nat.cast_pow, Real.log_pow] at hlog
  have hl := Real.log_pos (show (1:ℝ) < p by exact_mod_cast hp.one_lt)
  apply (mul_left_cancel₀ (show (k:ℝ)*Real.log p ≠ 0 by positivity))
  rw [hlog]
  field_simp
end MX48
