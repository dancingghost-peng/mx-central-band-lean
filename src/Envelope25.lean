import Divisor25
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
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


def soft (H : ℕ) (U : ℝ) : Prop :=
  64 ≤ U ∧ floorT⁻¹ ≤ U ∧ (∑' c, invsq c) ≤ U ∧
    ∀ n : ℕ, n ≤ H^16 → (n.divisors.card:ℝ) ≤ U/2

theorem soft_eventually {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ H : ℕ in atTop, soft H ((H:ℝ)^ε) := by
  have ht := (tendsto_rpow_atTop (y:=ε) he).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  have ht' := (tendsto_rpow_atTop (y:=ε/2) (by positivity)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [ht.eventually (eventually_ge_atTop 64),ht.eventually
    (eventually_ge_atTop floorT⁻¹),ht.eventually (eventually_ge_atTop (∑' c, invsq c)),
    ht'.eventually (eventually_ge_atTop 2),small_divisors (show 0 < ε/2 by positivity) 16,
    eventually_ge_atTop 1] with H a b c d g h
  refine ⟨a,b,c,fun n hn => (g n hn).trans ?_⟩
  change 2 ≤ (H:ℝ)^(ε/2) at d
  rw [le_div_iff₀ (by norm_num)]
  apply (mul_le_mul_of_nonneg_left d (by positivity : 0 ≤ (H:ℝ)^(ε/2))).trans
  rw [← Real.rpow_add (by positivity),add_halves]

variable {H N X : ℕ} {U : ℝ}
theorem soft.tau (z : soft H U) (h : N ≤ H^16) : (N.divisors.card:ℝ) ≤ U :=
  (z.2.2.2 N h).trans (by linarith [z.1])

theorem soft.max (z : soft H U) (h : N ≤ H^4) : (tauMax N:ℝ) ≤ U := by
  unfold tauMax
  rw [Nat.cast_add,Nat.cast_one]
  have hb : (((range (N^4+1)).sup (fun n => n.divisors.card):ℕ):ℝ) ≤ U/2 := by
    obtain ⟨n,hn,eq⟩ := exists_mem_eq_sup (range (N^4+1)) (nonempty_range_iff.mpr (Nat.succ_ne_zero _))
      (fun n => n.divisors.card)
    rw [eq]
    apply z.2.2.2
    exact (Nat.le_of_lt_succ (mem_range.mp hn)).trans (by
      simpa only [← pow_mul] using Nat.pow_le_pow_left h 4)
  linarith [z.1]

theorem soft.big (z : soft H U) : 1 ≤ U := by linarith [z.1]

theorem soft.old (z : soft H U) (h : N ≤ H^16) (g : X ≤ H^16) :
    nOld N X ≤ U^3 := by
  have hu := z.big
  unfold nOld
  rw [pow_succ U 2]
  exact mul_le_mul (pow_le_pow_left₀ (by positivity) (z.tau h) 2) (z.tau g)
    (by positivity) (by positivity)

end Estimate
end MX19
