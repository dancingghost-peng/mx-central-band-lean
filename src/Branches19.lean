import Matrix19
open Finset
noncomputable section
namespace MX19
set_option autoImplicit false
set_option maxHeartbeats 2000000
open MX18
open scoped ContDiff

open MeasureTheory
variable {X : ℕ} {D S : Finset ℕ} {v w : ℕ → ℂ}

/-- Only column data and elementary tests occur in these constructors.
There is no constructor taking a bound on the contracted matrix. -/
inductive Branch (X : ℕ) (D S : Finset ℕ) (v w : ℕ → ℂ) :
    (ℕ → ℕ → ℂ) → ℝ → Prop
  | keep {level P r M : ℕ} {Y Z V B : ℝ} {p : Test} (f : NewLevel level)
      (b : MX18.Box level P r Y Z D S p) (a : ℤ) (hw : w = axisWeight p Y r a)
      (hV : ∀ l ∈ S, ‖p.read (l/Y)‖ ≤ V)
      (c : ℕ → ℕ → ℂ) (cost : ℕ → ℝ) (h : ℕ → ℂ)
      (hc : ∀ i ∈ f.I, ∀ d ∈ M.divisors, ‖c i d‖ ≤ cost d)
      (hn : ∀ d ∈ M.divisors, 0 ≤ cost d)
      (hh : ∀ i ∈ f.I, ‖h i‖ ≤ B) (hp : 0 ≤ B) :
      Branch X D S v w (matrix (core f) M c h)
        (B * invoice level M X cost (retainFee f b V X))
  | sieve {level M : ℕ} {C U B : ℝ} (f : Family level) (ls : Sieve f X C U)
      (hd : ∀ d ∈ D, 0 < d ∧ d ≤ X) (hs : ∀ l ∈ S, 0 < l ∧ l ≤ X)
      (c : ℕ → ℕ → ℂ) (cost : ℕ → ℝ) (h : ℕ → ℂ)
      (hc : ∀ i ∈ f.I, ∀ d ∈ M.divisors, ‖c i d‖ ≤ cost d)
      (hn : ∀ d ∈ M.divisors, 0 ≤ cost d)
      (hh : ∀ i ∈ f.I, ‖h i‖ ≤ B) (hp : 0 ≤ B) :
      Branch X D S v w (matrix f M c h)
        (B * invoice level M X cost (lsFee level C U D S v w X))
  | eis (u z : ℕ → ℂ) (A B : ℕ → ℝ)
      (hu : ∀ d ∈ D, ‖u (X*d)‖ ≤ A d) (hz : ∀ l ∈ S, ‖z l‖ ≤ B l) :
      Branch X D S v w (eisMat u z)
        ((∑ d ∈ D, A d)*(∑ l ∈ S, ‖w l‖ * B l))

theorem Branch.bound {K : ℕ → ℕ → ℂ} {A : ℝ} (h : Branch X D S v w K A)
    (hx : 0 < X) (hv : ∀ d ∈ D, ‖v d‖ ≤ 1) :
    ‖contract D S X v w K‖ ≤ A := by
  cases h with
  | keep f b a hw hV c cost h hc hn hh hp =>
    subst w
    exact (matrix_le (core f) _ _ _ _ _ _ c h hh).trans
      (mul_le_mul_of_nonneg_left (bill_retained f b hx v a hv hV c cost hc hn) hp)
  | sieve f ls hd hs c cost h hc hn hh hp =>
    exact (matrix_le f _ _ _ _ _ _ c h hh).trans
      (mul_le_mul_of_nonneg_left (bill_missing ls hx hd hs v w c cost hc hn) hp)
  | eis u z A B hu hz => exact eis_le D S X v w u z A B hv hu hz

/-- Raw inverse Kuznetsov geometry in BK's variable sqrt(m*n)/c.
The Kloosterman function already includes the chosen sign. -/
def geometricSide (q : ℕ) (Kl : ℕ → ℕ → ℕ → ℂ) (H : ℝ → ℂ) (i j : ℕ) :=
  ∑' c : ℕ, if 0 < c ∧ q ∣ c then
    Kl i j c / (c:ℂ) * H (Real.sqrt ((i:ℝ)*j)/c) else 0

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}

theorem contract_integral (K : ℕ → ℕ → ℂ) (A : Ω → ℕ → ℕ → ℂ)
    (entry : ∀ d ∈ D, ∀ l ∈ S, K (X*d) l = ∫ t, A t (X*d) l ∂μ)
    (int : ∀ d ∈ D, ∀ l ∈ S, Integrable (fun t => A t (X*d) l) μ)
    (v w : ℕ → ℂ) :
    contract D S X v w K = ∫ t, contract D S X v w (A t) ∂μ := by
  unfold contract
  have hi (d : ℕ) (hd : d ∈ D) (l : ℕ) (hl : l ∈ S) :=
    (int d hd l hl).const_mul (v d * star (w l))
  rw [integral_finsetSum _ (fun d hd => integrable_finsetSum _ (hi d hd))]
  apply sum_congr rfl
  intro d hd
  rw [integral_finsetSum _ (hi d hd)]
  apply sum_congr rfl
  intro l hl
  rw [entry d hd l hl,integral_const_mul]

/-- Integral over disjoint spectral pieces. Counting measure is allowed.
No estimate of the total invoice is a hypothesis. -/
theorem spectral_assembly {q : ℕ} {Kl : ℕ → ℕ → ℕ → ℂ} {H : ℝ → ℂ}
    (hx : 0 < X) (hv : ∀ d ∈ D, ‖v d‖ ≤ 1)
    (A : Ω → ℕ → ℕ → ℂ) (fee : Ω → ℝ)
    (entry : ∀ d ∈ D, ∀ l ∈ S,
      geometricSide q Kl H (X*d) l = ∫ t, A t (X*d) l ∂μ)
    (int : ∀ d ∈ D, ∀ l ∈ S, Integrable (fun t => A t (X*d) l) μ)
    (br : ∀ t, Branch X D S v w (A t) (fee t))
    (hf : Integrable fee μ) :
    ‖contract D S X v w (geometricSide q Kl H)‖ ≤ ∫ t, fee t ∂μ := by
  rw [contract_integral _ A entry int]
  exact norm_integral_le_of_norm_le hf
    (Filter.Eventually.of_forall fun t => (br t).bound hx hv)
end MX19
