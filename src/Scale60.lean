import Final60
open Finset Filter
noncomputable section
namespace MX60
open MX59 MX49
open MX MX18 MX19 MX19.Estimate MX19.Estimate.Spec MX58
open scoped FourierTransform ContDiff Classical SchwartzMap
open Real MeasureTheory FourierTransform
set_option autoImplicit false
set_option maxHeartbeats 5400000
set_option maxRecDepth 18000

open MX48
variable {H i d W R X : ℕ} (f : MX57.Frame H i d)

def bandPrimes (X L : ℕ) := (Icc L (2*L)).filter fun c => c.Prime ∧ c.Coprime X
def reach (H i d L : ℕ) := (32*(N H i).n)/(L*(Qs d).n)

variable {L : ℕ}
theorem band_size (hl : 2*(L:ℝ) ≤ speed H) (c : ℕ) (hc : c ∈ bandPrimes X L) :
    (c:ℝ) ≤ speed H := (show (c:ℝ) ≤ 2*L by exact_mod_cast
      (mem_Icc.mp (mem_filter.mp hc).1).2).trans hl

include f in
theorem actual_primes (hl : 2*(L:ℝ) ≤ speed H) (X : ℕ) :
    ∀ c ∈ bandPrimes X L, c.Prime ∧ c.Coprime X ∧ c < J H i := by
  intro c hc
  obtain ⟨-,hc',hd⟩ := mem_filter.mp hc
  have hj' : speed H < (J H i:ℝ) := by
    rw [show (J H i:ℝ)=(H:ℝ)^(rowZ H i) from (row_j f).symm]
    apply Real.rpow_lt_rpow_of_exponent_lt f.h
    unfold rowZ
    have := f.Jl
    unfold MX49.ε at this
    linarith [f.box.loJ]
  exact ⟨hc',hd,by exact_mod_cast (band_size hl c hc).trans_lt hj'⟩

include f in
theorem actual_aux (h : Slow H) (hl : 2*(L:ℝ) ≤ speed H) (X : ℕ) :
    Auxiliary H i d (reach H i d L) X (bandPrimes X L) := by
  have hn := (N H i).pos
  constructor
  · exact actual_primes f hl X
  · intro c hc e he
    have := (mem_Icc.mp (mem_filter.mp hc).1).1
    have := (mem_Icc.mp (mem_filter.mp he).1).2
    omega
  · intro c hc
    exact (mul_le_mul (by linarith [h.tiny] : (4:ℝ) ≤ speed H) (band_size hl c hc)
      (by positivity) (by linarith [h.tiny])).trans (by rw [←sq];exact h.small (by decide))
  · intro c hc
    rw [div_le_iff₀ (by positivity)]
    have e : reach H i d L * (L*(Qs d).n) ≤ 32*(N H i).n := Nat.div_mul_le_self _ _
    have hc' := (mem_Icc.mp (mem_filter.mp hc).1).2
    have g := Nat.mul_le_mul_right (Qs d).n (Nat.mul_le_mul_left (reach H i d L) hc')
    exact_mod_cast (g.trans (by nlinarith only [e] :
      reach H i d L * (2*L) * (Qs d).n ≤ 64*(N H i).n))

include f in
theorem reach_le (hp : 0 < L) : reach H i d L ≤ J H i := by
  have hk := (K H i).pos
  have hq := (Qs d).pos
  have h : 32*(K H i).n ≤ (Qs d).n := by
    have ht := f.tiny
    have hv := f.q.1
    unfold MX49.ε at ht hv
    have g : (2:ℝ)^5*(K H i).n ≤ (Qs d).n := by
      rw [←logb_le_logb f.h (by positivity) (by positivity),logb_mul (by positivity) (by positivity),logb_pow]
      push_cast;linarith [f.Kh,f.box.hiK]
    norm_num at g
    exact_mod_cast g
  apply Nat.div_le_of_le_mul
  change 32*((K H i).n*J H i) ≤ _
  rw [←mul_assoc]
  exact Nat.mul_le_mul_right _ (h.trans (Nat.le_mul_of_pos_left _ hp))

end MX60
