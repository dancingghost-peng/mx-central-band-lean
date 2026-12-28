import Local75
open Finset Filter
noncomputable section
namespace MX75
open MX MX19 MX19.Estimate MX19.Estimate.Spec
open MX72 (centralTags)
open MX73 (allowed primes liftD changes old price)
open MX74 (floorSide gap chargeTag Sieve)
open Real
open scoped FourierTransform Classical ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 20000
variable {H d X M N l u R Z r W k t : ℕ} {P : Finset ℕ} {B : ℝ}

open MX54 (Ch prim LS)
open MX55 (barrier size)
open MX72 (keep D)
open MX48 (Ax)
variable {a b : ℕ → ℂ} {v q Y j : ℕ} {e : Ax} {Q : Finset ℕ}

variable {f g : (s : ℕ) → Ch s → ℂ}
open MX74 (I J m0 n0 number_zero step_mass weight period lowerWave upperWave)
open MX73.Shift (E)
variable {A C : Finset Two}

def budgetPhi (Z : ℕ) := exp 2 * (exp 4 * (1 + log Z))

theorem flat_phi (hz : 1 < Z) (hl : 1 ≤ log Z) (hm : log H ≤ Z) (hv : 0 < v) (hu : v ≤ H) :
    (v.totient:ℝ)⁻¹ ≤ budgetPhi Z / v := by
  have hp : 0 < (Z:ℝ) := by exact_mod_cast (show 0 < Z by omega)
  have hf := congrArg (fun x : ℚ => (x:ℝ)) (Nat.totient_eq_mul_prod_factors v)
  push_cast at hf
  have he : (v.totient:ℝ)⁻¹ = (∏ p ∈ v.primeFactors, factor p)/v := by
    rw [hf,mul_inv]
    unfold factor
    rw [prod_inv_distrib,div_eq_mul_inv,mul_comm]
    simp only [one_div]
  rw [he]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hs : v.primeFactors ⊆ omitted v Z H ∪ stock Z := by
    intro p h
    obtain ⟨ha,hb,_⟩ := Nat.mem_primeFactors.mp h
    have ht := (Nat.le_of_dvd hv hb).trans hu
    by_cases hg : p ∈ stock Z
    · exact mem_union_right _ hg
    exact mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr
      ⟨Nat.mem_primesBelow.mpr ⟨by omega,ha⟩,hg⟩,hb⟩)
  have hd : Disjoint (omitted v Z H) (stock Z) :=
    disjoint_left.mpr (fun _ h => (mem_sdiff.mp (mem_filter.mp h).1).2)
  apply (prod_le_prod_of_subset_of_one_le hs
    (fun _ h => (fp (Nat.prime_of_mem_primeFactors h)).le) ?_).trans
  · rw [prod_union hd]
    have hc : 2*log v/Z ≤ 2 := by
      rw [div_le_iff₀ hp]
      linarith [log_le_log (by positivity : (0:ℝ)<v) (Nat.cast_le.mpr hu)]
    apply mul_le_mul ((dropped hv (by omega) hl H).trans (exp_le_exp.mpr hc))
      (upper_mass hz) (pos_stock Z).le (by positivity)
  intro p h _
  apply one_factor
  rcases mem_union.mp h with h|h
  · exact (ip (mem_filter.mp h).1).1
  exact (Nat.mem_primesBelow.mp h).2

theorem phi_sum {V : Finset ℕ} (hz : 1 < Z) (hl : 1 ≤ log Z) (hm : log H ≤ Z)
    (ha : 0 < l) (hb : u ≤ H) (hs : V ⊆ Icc l u) :
    (∑ v ∈ V, (v.totient:ℝ)⁻¹) ≤ budgetPhi Z * ((u:ℝ)/l) := by
  have hp : 0 ≤ budgetPhi Z := by
    have h : 0 ≤ log Z := by linarith
    unfold budgetPhi;positivity
  have hcard : V.card ≤ u := (card_le_card hs).trans (by rw [Nat.card_Icc];omega)
  apply le_trans (b:=∑ _v ∈ V, budgetPhi Z / l)
  · apply sum_le_sum
    intro v hv
    obtain ⟨h1,h2⟩ := mem_Icc.mp (hs hv)
    exact (flat_phi hz hl hm (ha.trans_le h1) (h2.trans hb)).trans
      (div_le_div_of_nonneg_left hp (by positivity) (Nat.cast_le.mpr h1))
  rw [sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard)
    (by positivity : 0 ≤ budgetPhi Z / (l:ℝ))).trans_eq (by ring)

end MX75
