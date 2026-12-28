import Margins55
import Outside55
import Mathlib.NumberTheory.Bertrand
open Finset Filter
noncomputable section
namespace MX55
open MX MX19 MX19.Estimate MX48 MX49 MX50 MX53 MX54
open scoped FourierTransform ContDiff Classical
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000
open Real
variable {H W X i d t n : ℕ} {hw : 0 < W} {Q : Finset ℕ} {b : ℝ}

theorem t_small {a j : ℝ} (h : routeT a j) :
    7/64 + (3/2+7/64)*j - 1/2 < -7/1600 := by
  linarith [h.2.2.1]

def Wonly (r z k v : ℝ) :=
  1822/10000 < r ∧ r < z ∧ z < k ∧ k < v ∧ v < 4625/10000 ∧
  ¬routeB (r+z) ∧ ¬routeB (r+k) ∧ ¬routeB (r+v) ∧
  ¬routeT (r+v) r ∧ ¬routeT (z+k) z ∧ ¬routeT (z+v) z ∧
  routeW (z+k) z ∧ 521/1000 < z+k ∧ 261/1000 < z

def close55 (r w : ℝ) := w - 1/2000 < r ∧ r < w + 1/2000
theorem w_only {r z k v : ℝ}
    (hr : close55 r (185/1000)) (hz : close55 z (268/1000))
    (hk : close55 k (272/1000)) (hv : close55 v (275/1000)) : Wonly r z k v := by
  simp only [close55] at hr hz hk hv
  unfold Wonly routeB routeT routeW
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith,
    fun h => by linarith [h.2], fun h => by linarith [h.2], fun h => by linarith [h.2],
    fun h => by linarith [h.1], fun h => by linarith [h.2.2.1], fun h => by linarith [h.2.2.1],
    ⟨by linarith,by linarith,by linarith⟩,by linarith,by linarith⟩

def axis55 (H : ℕ) (w : ℝ) (p : ℕ) :=
  p.Prime ∧ Rough (cut H) p ∧ w*log H-3 < log p ∧ log p ≤ w*log H-log 2

theorem axis_prime (hl : 1000000 ≤ log H) (hh : 0 < H)
    (w : ℝ) (hw : 185/1000 ≤ w) : ∃ p, axis55 H w p := by
  let b := w*log H - log 4
  have four := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)
  have hb : 0 ≤ b := by unfold b;nlinarith
  have he : 1 ≤ exp b := one_le_exp hb
  have hn : ⌊exp b⌋₊ ≠ 0 := Nat.ne_of_gt (Nat.floor_pos.mpr he)
  obtain ⟨p,hp,hm,hu⟩ := Nat.exists_prime_lt_and_le_two_mul _ hn
  have h₁ := (Nat.floor_lt (exp_pos b).le).mp hm
  have h₂ : (p:ℝ) ≤ 2*exp b := (show (p:ℝ) ≤ 2*⌊exp b⌋₊ by exact_mod_cast hu).trans
    (mul_le_mul_of_nonneg_left (Nat.floor_le (exp_pos b).le) (by norm_num))
  have hv : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  have lo : w*log H-3 < log p := by
    have ht := log_lt_log (exp_pos b) h₁
    rw [log_exp] at ht
    unfold b at ht;linarith
  refine ⟨p,hp,⟨hp.one_lt,?_⟩,lo,?_⟩
  · intro l h
    rw [hp.primeFactors,mem_singleton] at h
    subst l
    apply (log_lt_log_iff (by unfold cut; positivity) hv).mp
    rw [cut,log_rpow (by positivity)]
    nlinarith
  have ht := log_le_log hv h₂
  rw [log_mul (by norm_num) (exp_pos b).ne',log_exp] at ht
  have hx : log 4 = log 2 + log 2 := by
    simpa only [show (2:ℝ)*2=4 by norm_num] using log_mul (by norm_num : (2:ℝ) ≠ 0) (by norm_num : (2:ℝ) ≠ 0)
  unfold b at ht
  linarith

theorem no_witness {x : Four} (hl : 1000000 ≤ log H)
    (hf : ∀ i, (184/1000)*log H < log (vec x i)) : excluded H (key x) := by
  rintro ⟨σ,y,hy,_,hb,hr⟩
  obtain ⟨⟨h,_⟩,_,_⟩ := tile_mem.mp hy
  have hu := (mem_Ico.mp (mem_filter.mp h).1).1
  change 2^Nat.log 2 (vec x (σ.symm 0)) ≤ y.u at hu
  have hc : vec x (σ.symm 0) < 2*y.u := by
    have h1 := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (vec x (σ.symm 0))
    rw [pow_succ'] at h1
    omega
  have hyu := (mem_filter.mp h).2.1
  have hxp : 0 < (vec x (σ.symm 0):ℝ) := by
    by_contra! hne
    have he := hf (σ.symm 0)
    rw [show (vec x (σ.symm 0):ℝ)=0 by exact le_antisymm hne (by positivity),log_zero] at he
    linarith
  have hh := log_lt_log hxp (show (vec x (σ.symm 0):ℝ)<2*y.u by exact_mod_cast hc)
  rw [log_mul (by norm_num) (by positivity)] at hh
  have hp : 1 < y.prod := by
    obtain ⟨⟨au,av⟩,ak,aj⟩ := tile_mem.mp hy
    exact one_lt_mul_of_lt_of_le (one_lt_mul_of_lt_of_le (mem_filter.mp ak).2.1
      (mem_filter.mp aj).2.1.le) (one_lt_mul_of_lt_of_le (mem_filter.mp au).2.1 (mem_filter.mp av).2.1.le).le
  have hy' := lt_of_lt_of_le (show (0:ℕ)<1 by decide) hp.le
  have hm := log_le_log (by positivity : 0 < (y.prod:ℝ)) (show (y.prod:ℝ) ≤ H by exact_mod_cast (show y.prod ≤ H by omega))
  have ht := (div_lt_iff₀ (log_pos (show (1:ℝ)<y.prod by exact_mod_cast hp))).mp hr.2.2.1
  linarith only [ht,hm,hf (σ.symm 0),hh,hl,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]

end MX55
