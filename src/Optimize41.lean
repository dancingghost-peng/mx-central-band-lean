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
theorem BB41.bound {x : ℝ} (B : BB41 p x) (hp : p.Prime) :
    |x| ≤ (p:ℝ)^((7:ℝ)/64) := by
  have pos : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  have gt : 1 < (p:ℝ) := by exact_mod_cast hp.one_lt
  apply optimize41 gt
  intro T t
  have t0 : 0 < T := (by positivity : 0 < (p:ℝ)^8).trans t
  obtain ⟨c,hc,r⟩ := B.supply
  obtain ⟨C,_,u⟩ := B.absSum T t
  obtain ⟨D,dpos,v⟩ := B.dual T t
  refine ⟨(2*D+16*C)*Real.log p / c,?_⟩
  filter_upwards [r,u,v,B.primes,eventually_gt_atTop (4:ℕ)] with d hd he hv hpr h4
  let Q := p^d
  have hQ : 4 < Q := lt_of_lt_of_le h4 (Nat.lt_pow_self hp.one_lt).le
  let g := fun b : ℕ => B.g ((b:ℝ)/((p:ℝ)^d)^8)
  have ge : g (Q^8) = 1 := by
    unfold g Q
    push_cast
    rw [div_self (by positivity),B.normed]
  have low := ampLower41 hQ (R:=B.R d) (fun q h => ⟨(hpr q h).1,(hpr q h).2.1⟩)
    B.a g ge (fun b => B.bounded _)
  have high := ampUpper41 hQ (R:=B.R d) (fun q h => (hpr q h).2.2.1) B.a g
    (show 0 ≤ D*T^d by positivity) (fun q h => by
      rw [show (Q:ℝ) = (p:ℝ)^d by simp [Q]]
      exact hv q h)
  have main : (|x|^64)^d ≤ ‖B.a (Q^8)‖ := by
    rw [show Q^8 = p^(8*d) by rw [mul_comm 8 d,pow_mul],B.atP,Complex.norm_real,Real.norm_eq_abs]
    have l := (localPower41 B.J B.top x (8*d)).trans (le_abs_self _)
    rwa [← pow_mul,show 8*(8*d) = 64*d by ring,pow_mul] at l
  have a : ((B.R d).card:ℝ) * (|x|^64)^d ≤ (2*D+16*C)*T^d := by
    refine (mul_le_mul_of_nonneg_left main (by positivity : 0 ≤ ((B.R d).card:ℝ))).trans
      (low.trans ((add_le_add high (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 16))).trans ?_))
    exact le_of_eq (by ring)
  have l := mul_le_mul_of_nonneg_right a (Real.log_nonneg (one_le_pow₀ gt.le (n:=d)))
  have g₀ := mul_le_mul_of_nonneg_right hd (by positivity : 0 ≤ (|x|^64)^d)
  rw [Real.log_pow] at l g₀
  apply le_of_mul_le_mul_left _ hc
  calc
    _ = c*(p:ℝ)^d*(|x|^64)^d := by rw [mul_pow];ring
    _ ≤ _ := g₀
    _ = ((B.R d).card:ℝ) * (|x|^64)^d * ((d:ℝ)*Real.log p) := by ring
    _ ≤ _ := l
    _ = _ := by field_simp
end Spec
end Estimate
end MX19
