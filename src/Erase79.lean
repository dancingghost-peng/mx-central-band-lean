import Bad79
import Trace79
import Charge79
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

theorem raw (w : Window H X M N P Q) (hm : m ∈ Icc 1 M)
    (hc : ∀ q ∈ Q, |c q| ≤ 1) (hp : ∀ p ∈ P, Nat.Prime p) (hx : 0<X)
    (hG : 0 ≤ G) (hN : G ≤ N) :
    G * (line X m P Q c ^ 2 - 2 * off X m (clean X P) Q c G) ≤
      price X * N * cap X N m P := by
  have he : line X m P Q c =
      line X m (clean X P) Q c + ∑ p ∈ marked X P, leg X m p Q c := by
    exact (sum_filter_add_sum_filter_not P (fun p => p.Coprime X) _).symm
  have hv : clean X P ⊆ P := filter_subset _ _
  have ht := smaller w hv
  have hh := per_m ht hm hx hG hN
  have hm1 := hh.trans (mul_le_mul_of_nonneg_left (cap_mono hv X N m) (by positivity))
  have hm2 := mul_le_mul_of_nonneg_left (strip ht hc m G) hG
  have hm3 := mul_le_mul hN (damage w hm hc hp hx) (sq_nonneg _) (Nat.cast_nonneg _)
  have hm4 := mul_le_mul_of_nonneg_left
    (two_sq (line X m (clean X P) Q c) (∑ p ∈ marked X P, leg X m p Q c)) hG
  rw [he]
  have ha := mul_le_mul_of_nonneg_right (ell_one X)
    (mul_nonneg (Nat.cast_nonneg N) (cap_nn X N m P))
  unfold price
  linarith only [hm1,hm2,hm3,hm4,ha]

def rest (X M : ℕ) (P Q : Finset ℕ) (c : ℕ → ℝ) (G : ℝ) (v : ℕ → ℝ) :=
  ∑ m ∈ Icc 1 M, v m * off X m (clean X P) Q c G

def full (X M : ℕ) (P Q : Finset ℕ) (c v : ℕ → ℝ) :=
  ∑ m ∈ Icc 1 M, v m * line X m P Q c ^2

theorem erase (w : Window H X M N P Q) (hc : ∀ q ∈ Q, |c q| ≤ 1)
    (hp : ∀ p ∈ P, Nat.Prime p) (hx : 0<X)
    (hG : 0<G) (hN : G ≤ N) (v : ℕ → ℝ) (hv : ∀ m, 0 ≤ v m ∧ v m ≤ 1) :
    full X M P Q c v ≤ 2 * rest X M P Q c G v + price X * N * mass X M N P / G := by
  rw [←sub_le_iff_le_add',le_div_iff₀ hG,full,rest,mass,mul_sum,←sum_sub_distrib,
    sum_mul,mul_sum]
  apply sum_le_sum
  intro m hm
  have hi := mul_le_mul_of_nonneg_left (raw w hm hc hp hx hG.le hN) (hv m).1
  have ht := mul_le_of_le_one_left
    (mul_nonneg (mul_nonneg (price_nn X) (Nat.cast_nonneg N)) (cap_nn X N m P)) (hv m).2
  exact (le_of_eq (by ring)).trans (hi.trans ht)

end MX79

