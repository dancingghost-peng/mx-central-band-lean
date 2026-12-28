import Core79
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

def divs (Q : Finset ℕ) (g : ℕ) := Q.filter (fun q => g ∣ q)
def active (X : ℕ) (G : ℝ) := (Icc 1 X).filter (fun g : ℕ => G < g ∧ X.Coprime g)
def score (X m p : ℕ) (Q : Finset ℕ) := ∑ q ∈ Q, |residue X q (m*p)|
def atom (X m p q : ℕ) (c : ℕ → ℝ) := c q * residue X q (m*p)
def small (X m p r : ℕ) (Q : Finset ℕ) (c : ℕ → ℝ) (G : ℝ) :=
  ∑ q ∈ Q, ∑ d ∈ Q, if (q.gcd d:ℝ) ≤ G then atom X m p q c * atom X m r d c else 0
def pay (X m p r : ℕ) (Q : Finset ℕ) (G : ℝ) :=
  ∑ g ∈ active X G, score X m p (divs Q g) * score X m r (divs Q g)
def leg (X m p : ℕ) (Q : Finset ℕ) (c : ℕ → ℝ) := ∑ q ∈ Q, atom X m p q c

theorem score_nn (X m p : ℕ) (Q : Finset ℕ) : 0 ≤ score X m p Q :=
  sum_nonneg fun _ _ => abs_nonneg _
theorem atom_abs (X m p : ℕ) (h : |c q| ≤ 1) : |atom X m p q c| ≤ |residue X q (m*p)| := by
  rw [atom,abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) h

theorem pair_price (w : Window H X M N P Q) (hc : ∀ q ∈ Q, |c q| ≤ 1)
    (m p r : ℕ) (G : ℝ) :
    leg X m p Q c * leg X m r Q c ≤ small X m p r Q c G + pay X m p r Q G := by
  have he : pay X m p r Q G =
      ∑ q ∈ Q, ∑ d ∈ Q, ∑ g ∈ active X G,
        (if g ∣ q then |residue X q (m*p)| else 0) *
        (if g ∣ d then |residue X d (m*r)| else 0) := by
    unfold pay score divs
    simp only [sum_filter,sum_mul]
    simp only [mul_sum]
    rw [sum_comm]
    exact sum_congr rfl (fun q _ => sum_comm)
  rw [he,leg,leg,sum_mul,small,←sum_add_distrib]
  apply sum_le_sum
  intro q hq
  rw [mul_sum,←sum_add_distrib]
  apply sum_le_sum
  intro d hd
  split
  · exact le_add_of_nonneg_right (sum_nonneg fun _ _ => by split_ifs <;> positivity)
  next h =>
    rw [zero_add]
    have hh : q.gcd d ∈ active X G := by
      obtain ⟨hl,hu⟩ := mem_Icc.mp (w.qs hq)
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.gcd_pos_of_pos_left d hl,
        (Nat.gcd_le_left d hl).trans hu⟩,lt_of_not_ge h,
        Nat.Coprime.of_dvd_right (Nat.gcd_dvd_left q d) (w.cp q hq)⟩
    apply le_trans _ (single_le_sum (f:=fun g : ℕ =>
      (if g ∣ q then |residue X q (m*p)| else 0) *
      (if g ∣ d then |residue X d (m*r)| else 0))
      (fun _ _ => by split_ifs <;> positivity) hh)
    rw [if_pos (Nat.gcd_dvd_left ..),if_pos (Nat.gcd_dvd_right ..)]
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact mul_le_mul (atom_abs _ _ _ (hc q hq)) (atom_abs _ _ _ (hc d hd))
      (abs_nonneg _) (abs_nonneg _)

end MX79

