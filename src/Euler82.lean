import Rank82
open Finset Filter
noncomputable section
namespace MX82
open MX Real MX79
open MX80 MX81
open MeasureTheory
open scoped FourierTransform ComplexConjugate
open MX53 (tau tn)
open MX76 (Env slack76 environs)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
variable {H X M N m n p q r g t a b k s w v l u i j d : ℕ}
variable {P Q S : Finset ℕ} {G A B U : ℝ} {c f : ℕ → ℝ}

variable {ρ : ℝ}

def local82 (ρ : ℝ) (p : ℕ) := (1-factor82 ρ p)⁻¹
theorem local_large (hr : 0<ρ) (p : ℕ) (hp : p.Prime)
    (h : 2≤(p:ℝ)^ρ) : local82 ρ p ≤ (p:ℝ)^ρ := by
  have ha : 0 < 1-factor82 ρ p := sub_pos.mpr
    ((le_abs_self _).trans_lt (by rw [←Real.norm_eq_abs];exact factor_lt hr hp))
  rw [local82,←one_div,div_le_iff₀ ha]
  have he : (p:ℝ)^ρ * factor82 ρ p = 1 := by
    change (p:ℝ)^ρ * (p:ℝ)^(-ρ) = 1
    rw [Real.rpow_neg (by positivity),mul_inv_cancel₀ (by linarith)]
  rw [mul_sub,mul_one,he]
  linarith

theorem euler_control (hr : 0<ρ) :
    ∃ C : ℝ, 1≤C ∧ ∀ X : ℕ, 0<X → euler82 X ρ ≤ C*(X:ℝ)^ρ := by
  have hh := ((tendsto_rpow_atTop hr).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually (eventually_ge_atTop (2:ℝ))
  obtain ⟨k,hk⟩ := eventually_atTop.1 hh
  let f (p : ℕ) := max 1 (local82 ρ p)
  have hf (p : ℕ) : 1 ≤ f p := le_max_left ..
  refine ⟨∏ p ∈ range k, f p,one_le_prod (fun p _ => hf p),?_⟩
  intro X hx
  let R := X.primeFactors
  have hR (p : ℕ) (h : p∈R) : p.Prime := (Nat.mem_primeFactors.mp h).1
  have he : euler82 X ρ = ∏ p ∈ R, local82 ρ p := by
    change (∏ p ∈ R with p.Prime, local82 ρ p) = _
    rw [filter_true_of_mem hR]
  rw [he]
  apply le_trans (b:=∏ p ∈ R, (if p<k then f p else 1)*(p:ℝ)^ρ)
  · apply Finset.prod_le_prod
    · intro p hp
      have he := factor_lt hr (hR p hp)
      rw [Real.norm_eq_abs] at he
      exact inv_nonneg.mpr (sub_nonneg.mpr ((le_abs_self _).trans he.le))
    intro p hp
    split
    · have hu : 1 ≤ (p:ℝ)^ρ :=
        Real.one_le_rpow (by exact_mod_cast (hR p hp).one_lt.le) hr.le
      exact (le_max_right ..).trans (le_mul_of_one_le_right
        (show 0 ≤ f p from zero_le_one.trans (hf p)) hu)
    next hg =>
      rw [one_mul]
      exact local_large hr p (hR p hp) (hk p (le_of_not_gt hg))
  rw [prod_mul_distrib,←prod_filter,Real.finsetProd_rpow R (fun p : ℕ => (p:ℝ))
    (fun p _ => Nat.cast_nonneg _) ρ]
  have hsub : R.filter (fun p => p<k) ⊆ range k :=
    fun p hp => mem_range.mpr (mem_filter.mp hp).2
  refine mul_le_mul (prod_le_prod_of_subset_of_one_le hsub
    (fun p _ => zero_le_one.trans (hf p)) (fun p _ _ => hf p)) ?_
    (by positivity) (by exact zero_le_one.trans (one_le_prod (fun p _ => hf p)))
  apply Real.rpow_le_rpow (by positivity) _ hr.le
  have hp := Nat.le_of_dvd hx (Nat.prod_primeFactors_dvd X)
  have hh' := (Nat.cast_le (α:=ℝ)).mpr hp
  rw [Nat.cast_prod] at hh'
  exact hh'

end MX82

