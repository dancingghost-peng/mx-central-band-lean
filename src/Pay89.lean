import Mass89
open Finset Filter Real
noncomputable section
namespace MX89
open MX MX19 MX48 MX53
open scoped Classical Topology
set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 16000
variable {H X q t l n d m p v i j r k N : ℕ} {Q S : Finset ℕ} {B Z : ℝ}

def bill (H X : ℕ) (S : Finset ℕ) (k : ℕ) := ∑ n ∈ S, tau n ^ k * price H X n
def W (k : ℕ) : ℝ := 2^k*(cost k+4^k)
def R (k : ℕ) := 2^(2*k)+6
def Sfee (k : ℕ) (c : ℝ) := cost (2*k)+ W 4 + c

theorem young {x y a : ℝ} (h : 0 < a) : x*y ≤ x^2/a + y^2*a := by
  field_simp
  nlinarith [sq_nonneg (x-y*a),sq_nonneg (x+y*a)]

theorem spare (x y : ℝ) {L : ℝ} (hl : 0<L) (k : ℕ) :
    x^k*y ≤ x^(2*k)/L^R k + y^4/L^22 + L^(2*R k+22) := by
  refine (young (x:=x^k) (y:=y) (by positivity : 0 < L^R k)).trans ?_
  have h := young (x:=y^2) (y:=L^R k) (by positivity : 0 < L^22)
  rw [mul_comm 2 k,pow_mul,add_assoc,pow_add,mul_comm 2 (R k),pow_mul L (R k)]
  apply add_le_add_right
  rw [show y^4 = (y^2)^2 by ring]; exact h

theorem divisorCost (a : Room H) (hs : S ⊆ Icc 1 (H/2)) (k : ℕ) :
    (∑ n ∈ S, tau n^k / logScale H^(2^k+6:ℕ)) ≤ cost k * fee H := by
  have hp := a.pos
  rw [←sum_div]
  have sub : S ⊆ Icc 1 (2*H) := hs.trans (Icc_subset_Icc (by omega) (by omega))
  refine (div_le_div_of_nonneg_right (onSet a sub k) (by positivity)).trans ?_
  unfold fee
  rw [pow_add]
  field_simp;exact le_rfl

theorem shiftCost (a : Room H) (hx : H ≤ X) (hu : X < 2*H) (hs : S ⊆ Icc 1 (H/2))
    (k : ℕ) (hk : k=2 ∨ k=4) :
    (∑ n ∈ S, price H X n^k / logScale H^(2^k+6:ℕ)) ≤ W k * fee H := by
  have hp := a.pos
  rw [←sum_div]
  refine (div_le_div_of_nonneg_right (weights a hx hu hs k hk) (by positivity)).trans ?_
  unfold fee W
  rw [pow_add]
  field_simp;exact le_rfl

theorem sparse (a : Room H) (hx : H ≤ X) (hu : X < 2*H) (hs : S ⊆ Icc 1 (H/2))
    (k : ℕ) {c : ℝ} (hc : (S.card:ℝ) * logScale H^(2*R k+28) ≤ c * H) :
    bill H X S k ≤ Sfee k c * fee H := by
  unfold bill Sfee
  refine (sum_le_sum fun n (_:n∈S) => spare (tau n) (price H X n) a.pos k).trans ?_
  rw [sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,add_mul,add_mul]
  refine add_le_add (add_le_add (divisorCost a hs (2*k)) (shiftCost a hx hu hs 4 (Or.inr rfl))) ?_
  have hp := a.pos
  unfold fee
  rw [←mul_div_assoc,le_div_iff₀ (by positivity),mul_assoc,←pow_add]
  exact hc

theorem heavy (a : Room H) (hx : H ≤ X) (hu : X < 2*H) (hs : S ⊆ Icc 1 (H/2))
    (hc : ∀ n ∈ S, logScale H^40 ≤ tau n) :
    bill H X S 2 ≤ (cost 6 + W 2) * fee H := by
  rw [bill,add_mul]
  refine le_trans ?_ (add_le_add (divisorCost a hs 6) (shiftCost a hx hu hs 2 (Or.inl rfl)))
  rw [←sum_add_distrib]
  apply sum_le_sum
  intro n hn
  have hp := a.pos
  have hpos : 0 ≤ price H X n := add_nonneg (tn _) (by positivity)
  have f := mul_le_mul_of_nonneg_right (hc n hn)
    (show 0 ≤ tau n^2 * price H X n from mul_nonneg (sq_nonneg _) hpos)
  have g := young (x:=tau n^3) (y:=price H X n) (by positivity : 0 < logScale H^30)
  apply le_of_mul_le_mul_left _ (by positivity : 0 < logScale H^40)
  refine f.trans ?_
  rw [←mul_assoc,←pow_succ' (tau n)]
  refine g.trans ?_
  change _ ≤ _ * (tau n ^ 6 / logScale H ^ 70 + price H X n ^ 2 / logScale H ^ 10)
  exact le_of_eq (by field_simp)
end MX89
