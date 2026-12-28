import Pair79
import High79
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

def off (X m : ℕ) (P Q : Finset ℕ) (c : ℕ → ℝ) (G : ℝ) :=
  ∑ p ∈ P, ∑ r ∈ P, if p=r then 0 else small X m p r Q c G
def line (X m : ℕ) (P Q : Finset ℕ) (c : ℕ → ℝ) := ∑ p ∈ P, leg X m p Q c

theorem leg_le (X m p : ℕ) (hc : ∀ q ∈ Q, |c q| ≤ 1) :
    |leg X m p Q c| ≤ score X m p Q :=
  (abs_sum_le_sum_abs ..).trans (sum_le_sum fun q hq => atom_abs X m p (hc q hq))

theorem account (X m : ℕ) (P Q : Finset ℕ) (G : ℝ) :
    (∑ p ∈ P, ∑ r ∈ P, pay X m p r Q G) = high X m P Q G := by
  have ha (p : ℕ) :
      (∑ r ∈ P, pay X m p r Q G) =
      ∑ g ∈ active X G, score X m p (divs Q g) * ∑ r ∈ P, score X m r (divs Q g) := by
    unfold pay
    rw [sum_comm]
    simp only [mul_sum]
  simp only [ha]
  rw [sum_comm]
  apply sum_congr rfl
  intro g _
  rw [←sum_mul,sq]
  rfl

theorem strip (w : Window H X M N P Q) (hc : ∀ q ∈ Q, |c q| ≤ 1) (m : ℕ) (G : ℝ) :
    line X m P Q c ^2 ≤ off X m P Q c G + (diag X m P Q + high X m P Q G) := by
  have hh : diag X m P Q =
      ∑ p ∈ P, ∑ r ∈ P, if p=r then score X m p Q ^2 else 0 := by
    symm
    exact sum_congr rfl fun p hp => by simp [hp,score]
  rw [hh,←account,line,sq,sum_mul,off,←sum_add_distrib,←sum_add_distrib]
  apply sum_le_sum
  intro p _
  rw [mul_sum,←sum_add_distrib,←sum_add_distrib]
  apply sum_le_sum
  intro r _
  by_cases h : p=r
  · subst r
    rw [if_pos rfl,if_pos rfl,zero_add,←sq]
    apply le_add_of_le_of_nonneg _ (sum_nonneg fun g _ =>
      mul_nonneg (score_nn ..) (score_nn ..))
    rw [←sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (leg_le X m p hc) _
  rw [if_neg h,if_neg h,zero_add]
  exact pair_price w hc _ _ _ _

theorem smaller (w : Window H X M N P Q) (hs : S ⊆ P) : Window H X M N S Q :=
  ⟨w.side,w.low,hs.trans w.ps,w.qs,w.cp,fun p hp => w.fit p (hs hp)⟩
theorem cap_mono (hs : S ⊆ P) (X N m : ℕ) : cap X N m S ≤ cap X N m P :=
  add_le_add_left (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => pow_nonneg (tn _) _)) _

end MX79

