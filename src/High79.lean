import Hit79
import Harm79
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

theorem high_price (w : Window H X M N P Q) (hm : m ∈ Icc 1 M) (hx : 0<X)
    (hG : 0 ≤ G) (hN : G ≤ N) :
    G * high X m P Q G ≤ 32*(N:ℝ) * cap X N m P := by
  let S := (Icc 1 X).filter (fun g : ℕ => G < (g:ℝ) ∧ X.Coprime g)
  have hs : S ⊆ Icc 1 X := filter_subset .. 
  have ha (g : ℕ) (h : g ∈ S) : G ≤ g ∧ X.Coprime g :=
    ⟨(mem_filter.mp h).2.1.le,(mem_filter.mp h).2.2⟩
  let C (g : ℕ) := ∑ q ∈ Q.filter (fun q => g ∣ q), 1/(q.totient:ℝ)
  have h1 : high X m P Q G ≤ ∑ g ∈ S, (2 * hit X m g P ^2 + (2*(P.card:ℝ)^2) * C g ^2) := by
    apply sum_le_sum
    intro g _
    apply (pow_le_pow_left₀ (sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _)
      (lifted w hm g) 2).trans
    exact (two_sq _ _).trans_eq (by unfold C;ring)
  apply (mul_le_mul_of_nonneg_left h1 hG).trans
  rw [sum_add_distrib,←mul_sum,←mul_sum,mul_add,mul_left_comm G 2,
    mul_left_comm G (2 * (P.card:ℝ)^2)]
  apply (add_le_add (mul_le_mul_of_nonneg_left (tail_hit w hm hG hN hs ha) (by norm_num : (0:ℝ) ≤ 2))
    (mul_le_mul_of_nonneg_left (tail_center hx w.qs hs (fun g h => (ha g h).1))
      (by positivity : 0 ≤ 2*(P.card:ℝ)^2))).trans
  have ht : 0 ≤ ∑ p ∈ P, tau (X-m*p)^3 := sum_nonneg fun _ _ => pow_nonneg (tn _) _
  have he := ell_one X
  unfold cap
  linarith [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) w.num 2)
    (by positivity : 0 ≤ ell X ^ 5),mul_nonneg (Nat.cast_nonneg (α:=ℝ) N) ht]

theorem per_m (w : Window H X M N P Q) (hm : m ∈ Icc 1 M) (hx : 0<X)
    (hG : 0 ≤ G) (hN : G ≤ N) :
    G * (diag X m P Q + high X m P Q G) ≤ 48*(N:ℝ) * cap X N m P := by
  have h := mul_le_mul hN (diag_price w hm) (sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)
  linarith [high_price w hm hx hG hN]

end MX79

