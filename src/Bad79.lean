import Pair79
import Diag79
open Finset Filter
noncomputable section
namespace MX79
open MX Real
open MX53 (tau tn)
open MX76 (U Env slack76 environs)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 20000
variable {H X M N m n p q r g t a b l u i j d : ℕ}
variable {P Q S : Finset ℕ} {G A B : ℝ} {c f : ℕ → ℝ}

def marked (X : ℕ) (P : Finset ℕ) := P.filter fun p => ¬p.Coprime X
def clean (X : ℕ) (P : Finset ℕ) := P.filter fun p => p.Coprime X
theorem no_bad (hp : ∀ p ∈ P, Nat.Prime p) (hx : 0<X) :
    ((marked X P).card:ℝ) ≤ 2*ell X := by
  have hs : marked X P ⊆ X.primeFactors := by
    intro p h
    obtain ⟨ha,hb⟩ := mem_filter.mp h
    exact Nat.mem_primeFactors.mpr ⟨hp p ha,
      of_not_not (fun h => hb ((hp p ha).coprime_iff_not_dvd.mpr h)),hx.ne'⟩
  apply ((Nat.cast_le.mpr (card_le_card hs)).trans (MX78.factor_count hx)).trans
  unfold ell
  linarith

theorem damage (w : Window H X M N P Q) (hm : m ∈ Icc 1 M)
    (hc : ∀ q ∈ Q, |c q| ≤ 1) (hp : ∀ p ∈ P, Nat.Prime p) (hx : 0<X) :
    (∑ p ∈ marked X P, leg X m p Q c)^2 ≤
      2 * ell X * (16 * cap X N m P) := by
  apply (MX76.step _ _).trans
  have hh : (∑ p ∈ marked X P, leg X m p Q c ^2) ≤ diag X m P Q := by
    apply le_trans (b:=∑ p ∈ marked X P, score X m p Q ^2)
    · apply sum_le_sum
      intro p _
      rw [←sq_abs]
      have he : |leg X m p Q c| ≤ score X m p Q :=
        (abs_sum_le_sum_abs ..).trans (sum_le_sum fun q hq => atom_abs X m p (hc q hq))
      exact pow_le_pow_left₀ (abs_nonneg _) he _
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)
  have he := ell_one X
  exact mul_le_mul (no_bad hp hx) (hh.trans (diag_price w hm))
    (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)

theorem level_unit {p₁ p₂ t₁ t₂ : ℕ}
    (h : p₁ ∈ clean X P) (i : p₂ ∈ clean X P)
    (j : t₁ ∈ clean X P) (k : t₂ ∈ clean X P) :
    X.Coprime ((t₁*t₂)*(p₁*p₂)) := by
  simp only [Nat.coprime_mul_iff_right]
  exact ⟨⟨(mem_filter.mp j).2.symm,(mem_filter.mp k).2.symm⟩,
    (mem_filter.mp h).2.symm,(mem_filter.mp i).2.symm⟩

end MX79

