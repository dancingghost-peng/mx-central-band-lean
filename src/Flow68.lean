import Shell67
open Finset Filter MeasureTheory Real
noncomputable section
namespace MX68
open MX MX18 MX19 MX19.Estimate MX19.Estimate.Spec MX49 MX58 MX67
open scoped FourierTransform Classical
set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 16000
variable {N j x y : ℕ} {L η ξ Z : ℝ} {sg : ℤ} {s : Seeds32}

/-- Only the rows in N.divisors enter the sum. The others are filled
with the row at 1 so the dependent row field is total. -/
def label (N i : ℕ) := if i ∈ N.divisors then i else 1

theorem label_dvd (N i : ℕ) : label N i ∣ N := by
  unfold label
  split
  · exact Nat.dvd_of_mem_divisors ‹_›
  exact one_dvd _

def diag (i k : ℕ) : ℂ := if i=k then 1 else 0

theorem diag_orth (I : Finset ℕ) : Ortho I diag := by
  intro i hi k hk
  rw [sum_eq_single_of_mem i hi]
  · simp [diag]
  intro b _ hb
  simp [diag,hb]

theorem diag_rot {I : Finset ℕ} {i : ℕ} (hi : i ∈ I) (a : ℕ → ℕ → ℂ) (n : ℕ) :
    rotate I diag a i n = a i n := by
  unfold rotate
  rw [sum_eq_single_of_mem i hi]
  · simp [diag]
  intro b _ hb
  simp [diag,Ne.symm hb]

def atHeight (j : ℕ) (u : ℝ) := if boxJ u = j then u else 0

theorem seed_bound (hz : lower113 Z) (hn : 0 < N)
    (hl : 2*Z*(N.divisors.card:ℝ) ≤ L) (j : ℕ) (u : ℝ) (n : ℕ) (h : 0 < n) :
    ‖lead N (atHeight j u) (recip (atHeight j u)) n‖ ≤ L * ht58 j := by
  have hz' := hz.1
  have hL : 0 ≤ L := le_trans (by positivity) hl
  unfold atHeight
  by_cases he : boxJ u = j
  · simp only [if_pos he]
    have hrec := zeta_height (zeta31 hz (le_refl (2*Z)) u) (by positivity)
    have hc := (eisData N 1 hn _ hrec).first n h
    change ‖lead N u (recip u) n‖ ≤ 2*Z*N.divisors.card*2^boxJ u at hc
    rw [he] at hc
    apply hc.trans
    exact mul_le_mul hl (show (2:ℝ)^j ≤ ht58 j by unfold ht58;linarith [pow_pos (by norm_num : (0:ℝ)<2) j])
      (by positivity) hL
  · simp only [if_neg he]
    simp [lead,recip]
    exact mul_nonneg hL (zero_le_one.trans (ht_ge j))

def row (hz : lower113 Z) (hn : 0 < N)
    (hl : 2*Z*(N.divisors.card:ℝ) ≤ L) (j : ℕ) (u : ℝ) (i : ℕ) :
    ERow N (L*ht58 j)
      (eisen N (label N i) (atHeight j u) (recip (atHeight j u))) where
  c := 1
  m1 := 1
  m2 := label N i
  div := by simpa using label_dvd N i
  seed := lead N (atHeight j u) (recip (atHeight j u))
  mag := seed_bound hz hn hl j u
  coeff _ := inner N (label N i) (atHeight j u)
  unit _ := inner_bound _ _ _
  formula n _ := by simp only [eisen,one_mul]

def fibre (hz : lower113 Z) (hn : 0 < N)
    (hl : 2*Z*(N.divisors.card:ℝ) ≤ L) (j : ℕ) (u : ℝ) :
    Flow N L (ht58 j) where
  I := N.divisors
  coeff i := eisen N (label N i) (atHeight j u) (recip (atHeight j u))
  row := row hz hn hl j u
  ident _ := 0
  range _ _ := by exact Nat.zero_lt_one
  inj := by
    intro i hi k hk e
    change ((1:ℕ), 1*(1*label N i), (0:ℕ)) = (1, 1*(1*label N k), 0) at e
    change i ∈ N.divisors at hi
    change k ∈ N.divisors at hk
    simpa [label,hi,hk] using e
  rot := diag
  orth := diag_orth _

def weight (χ : ℝ → ℂ) (sg : ℤ) (j : ℕ) (t u : ℝ) (_i : ℕ) : ℂ :=
  if boxJ u = j then transformE χ sg t u else 0

theorem mode (χ : ℝ → ℂ) (sg : ℤ) (j : ℕ) (t u : ℝ) (i : ℕ) :
    Mode χ sg t j (weight χ sg j t u i) := by
  unfold weight
  split
  next h => rw [←h]; exact continuous_mode u
  exact Mode.empty

end MX68
