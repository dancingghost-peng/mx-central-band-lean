import Row41
open MeasureTheory Filter Set Real
open scoped Topology UpperHalfPlane ENNReal ContDiff
noncomputable section
namespace MX19
namespace Estimate
namespace Spec
set_option autoImplicit false
set_option maxHeartbeats 900000

open scoped MatrixGroups Modular Pointwise ComplexInnerProductSpace
open CongruenceSubgroup ModularGroup Finset
open scoped Classical
variable {n m i j p q k : ℕ} {h : Bool} {F G H : Field31} {f g : ℍ → ℂ}
open scoped NNReal
variable {T a b r s : ℝ} {z w : ℂ}
theorem margin41 {P e : ℝ} (h : 0 < P) (b : P^e < T) :
    ∃ v : ℝ, e < v ∧ P^v < T := by
  have u : Continuous (fun t : ℝ => P^t) := by have := h.ne'; fun_prop
  obtain ⟨v,i,j⟩ := ((show ∀ᶠ v in 𝓝[>] e, e < v from self_mem_nhdsWithin).and
    ((u.continuousWithinAt : ContinuousWithinAt _ (Ioi e) e).eventually (gt_mem_nhds b))).exists
  exact ⟨v,i,j⟩

theorem seriesFinite41 {a : ℕ → ℂ} (z : a 0 = 0) {σ : ℝ} (s : 1 < σ)
    (h : Summable fun b : ℕ => ‖a b‖ / (b:ℝ)^σ) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 0 < N →
      ∑ b ∈ Finset.range (N+1), ‖a b‖ ≤ C*(N:ℝ)^σ := by
  let f (b : ℕ) := ‖a b‖ / (b:ℝ)^σ
  have pos (b : ℕ) : 0 ≤ f b := by unfold f;positivity
  refine ⟨(∑' b, f b)+1,add_pos_of_nonneg_of_pos (tsum_nonneg pos) one_pos,?_⟩
  intro N hN
  have l : ∑ b ∈ Finset.range (N+1), f b ≤ (∑' b, f b)+1 :=
    (h.sum_le_tsum _ (fun b _ => pos b)).trans (le_add_of_nonneg_right zero_le_one)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right l (by positivity : 0 ≤ (N:ℝ)^σ))
  rw [sum_mul]
  refine sum_le_sum fun b hb => ?_
  by_cases e : b = 0
  · subst b
    rw [z,norm_zero]
    exact mul_nonneg (pos _) (by positivity)
  have q : 0 < (b:ℝ) := by positivity
  have d := Real.rpow_le_rpow q.le
    (by exact_mod_cast (Nat.le_of_lt_succ (mem_range.mp hb)) : (b:ℝ) ≤ N) (by linarith : 0 ≤ σ)
  exact le_trans (le_of_eq (div_mul_cancel₀ _ (Real.rpow_pos_of_pos q σ).ne').symm)
    (mul_le_mul_of_nonneg_left d (pos b))

theorem series41 (hp : p.Prime) {a : ℕ → ℂ} (hz : a 0 = 0)
    (abs : ∀ σ : ℝ, 1 < σ → Summable fun b : ℕ => ‖a b‖ / (b:ℝ)^σ)
    (t : (p:ℝ)^8 < T) : ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℕ in atTop,
    ∑ b ∈ Finset.range (2*(p^d)^8+1), ‖a b‖ ≤ C*T^d := by
  have pos := hp.pos
  obtain ⟨σ,s,b⟩ := margin41 (P:=(p:ℝ)^8) (e:=1) (by positivity) (by rwa [Real.rpow_one])
  obtain ⟨C,u,v⟩ := seriesFinite41 hz s (abs _ s)
  refine ⟨C*2^σ,by positivity,Eventually.of_forall fun d => ?_⟩
  refine (v (2*(p^d)^8) (by positivity)).trans ?_
  push_cast
  rw [Real.mul_rpow (by norm_num) (by positivity),← pow_mul, mul_comm d 8,pow_mul,
    ← Real.rpow_natCast_mul (by positivity),mul_comm (d:ℝ) σ,
    Real.rpow_mul_natCast (by positivity),← mul_assoc]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) b.le _) (by positivity)
end Spec
end Estimate
end MX19
