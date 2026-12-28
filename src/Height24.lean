import Piece24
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

open scoped Function
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}

structure Shells (μ : Measure Ω) where
  j : Ω → ℕ
  count : ℝ
  nn : 0 ≤ count
  meas : ∀ i, MeasurableSet {o | j o = i}
  fin : ∀ i, μ {o | j o = i} ≠ ⊤
  size : ∀ i, μ.real {o | j o = i} ≤ count * 2^i

namespace Shells
variable (a : Shells μ)
def tail (n : ℕ) : Set Ω := {o | n ≤ a.j o}
def price (o : Ω) := (1/4:ℝ)^a.j o

theorem pay (n : ℕ) : IntegrableOn a.price (a.tail n) μ ∧
    (∫ o in a.tail n, a.price o ∂μ) ≤ a.count*(1/2:ℝ)^n*2 := by
  let F := fun i : ℕ => {o | a.j o = n+i}
  have hm (i : ℕ) : MeasurableSet (F i) := a.meas _
  have hd : Pairwise (Disjoint on F) := by
    intro i j h
    apply Set.disjoint_left.mpr
    intro x hx hx'
    exact h (Nat.add_left_cancel (show n+i = n+j from Eq.trans (Eq.symm hx) hx'))
  have he : a.tail n = ⋃ i, F i := by
    ext o
    simp only [tail,F,Set.mem_iUnion,Set.mem_ofPred_eq]
    exact le_iff_exists_add
  have hi (i : ℕ) : IntegrableOn a.price (F i) μ := by
    have hv : IntegrableOn (fun _ : Ω => (1/4:ℝ)^(n+i)) (F i) μ := integrableOn_const (a.fin _)
    apply hv.congr
    filter_upwards [ae_restrict_mem (hm i)] with o ho
    change a.j o = n+i at ho
    simp [price,ho]
  have hv (i : ℕ) : (∫ o in F i, a.price o ∂μ) ≤ a.count*(1/2:ℝ)^n*(1/2:ℝ)^i := by
    have h₀ : (∫ o in F i, a.price o ∂μ) = μ.real (F i)*(1/4:ℝ)^(n+i) := by
      rw [← smul_eq_mul,← setIntegral_const]
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (hm i)] with o ho
      change a.j o = n+i at ho
      simp [price,ho]
    rw [h₀]
    apply (mul_le_mul_of_nonneg_right (a.size (n+i)) (by positivity : 0 ≤ (1/4:ℝ)^(n+i))).trans
    rw [mul_assoc,← mul_pow,show (2:ℝ)*(1/4) = 1/2 by norm_num,pow_add,mul_assoc]
  have hg := (summable_geometric_of_lt_one (by norm_num : (0:ℝ)≤1/2)
      (by norm_num : (1:ℝ)/2<1)).mul_left (a.count*(1/2:ℝ)^n)
  have h₀ (o : Ω) : 0 ≤ a.price o := by unfold price; positivity
  have hb := Summable.of_nonneg_of_le (fun i => integral_nonneg (μ:=μ.restrict (F i)) h₀) hv hg
  have ht : IntegrableOn a.price (⋃ i, F i) μ := by
    apply integrableOn_iUnion_of_summable_integral_norm hi
    simp only [Real.norm_of_nonneg (h₀ _)]
    exact hb
  rw [he,integral_iUnion hm hd ht]
  refine ⟨ht,(hb.tsum_le_tsum hv hg).trans ?_⟩
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

theorem full : Integrable a.price μ ∧ (∫ o, a.price o ∂μ) ≤ a.count*2 := by
  have he : a.tail 0 = Set.univ := by ext; simp [tail]
  simpa [he] using a.pay 0
end Shells
end Estimate
end MX19
