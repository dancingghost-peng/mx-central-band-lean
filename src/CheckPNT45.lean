import Primes44
import Mathlib.NumberTheory.Chebyshev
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

open Module Module.End
open ArithmeticFunction
def psiAP45 (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.range N, if n % 4 = 3 then vonMangoldt n else 0

/-- Specialization of WeakPNT_AP for a=3 and q=4 with cumsum on range N. -/
def WeakAP45 := Tendsto (fun N : ℕ => psiAP45 N / N) atTop
  (𝓝 (1 / ((4:ℕ).totient:ℝ)))

theorem removePowers45 (N : ℕ) :
    0 ≤ psiAP45 N - total44 N ∧
    psiAP45 N - total44 N ≤ Chebyshev.psi N - Chebyshev.theta N := by
  let t := (Finset.range N).filter fun n => n % 4 = 3 ∧ ¬ n.Prime
  have e : psiAP45 N - total44 N = ∑ n ∈ t, vonMangoldt n := by
    unfold psiAP45 total44 small44 t
    rw [Finset.sum_filter,Finset.sum_filter,← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : i.Prime
    · simp [h,vonMangoldt_apply_prime h]
    simp [h]
  rw [e,Chebyshev.psi_sub_theta_eq_sum_not_prime,Nat.floor_natCast]
  refine ⟨sum_nonneg (fun _ _ => vonMangoldt_nonneg),?_⟩
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => vonMangoldt_nonneg)
  intro i h
  obtain ⟨a,b,c⟩ := Finset.mem_filter.mp h
  exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega,(mem_range.mp a).le⟩,c⟩

theorem pntFromAP45 (h : WeakAP45) : PNT44 := by
  obtain ⟨C,hC⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  have e : Tendsto (fun N : ℕ => C * (Real.sqrt N)⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp
      (tendsto_natCast_atTop_atTop (R:=ℝ)))).const_mul C
  have d : Tendsto (fun N : ℕ => (psiAP45 N - total44 N)/N) atTop (𝓝 0) := by
    apply squeeze_zero _ _ e
    · intro N
      exact div_nonneg (removePowers45 N).1 (by positivity)
    intro N
    refine (div_le_div_of_nonneg_right ((removePowers45 N).2.trans (hC N)) (by positivity)).trans_eq ?_
    have s := Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) N)
    by_cases hn : N = 0
    · simp [hn]
    have u : (0:ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hn
    have v := Real.sqrt_pos.mpr u
    field_simp
    nlinarith [congrArg (fun x : ℝ => C*x) s]
  unfold WeakAP45 at h
  have t : (4:ℕ).totient = 2 := by decide
  simpa only [PNT44,t, Nat.cast_ofNat,sub_zero,sub_div,sub_sub_cancel] using h.sub d

#print axioms removePowers45
#print axioms pntFromAP45

end Spec
end Estimate
end MX19
