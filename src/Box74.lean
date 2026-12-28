import Multi74
import Slab74
open Finset Filter
noncomputable section
namespace MX74
open MX MX19 MX19.Estimate MX73.Shift
open MX54 (nearInt)
open Real
open scoped FourierTransform Classical ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 20000
variable {H d X M N p r h k U V w T : ℕ} {P : Finset ℕ}

open MX19.Estimate.Spec
variable {A C : Finset Two} {lo t : ℕ}
def observe (X d p lo t n : ℕ) :=
    if lo < n ∧ n ≤ t then row X d p n else 0

def rect (A C : Finset Two) (X d p lo t : ℕ) :=
  ∑ x ∈ A, ∑ y ∈ C, observe X d p lo t (times x * times y)

theorem to_slab (ha : A.image times ⊆ Icc M (2*M)) (C : Finset Two) (X d p lo t : ℕ) :
    rect A C X d p lo t =
      (MX53.B:ℂ)^2 * slab M (C.image times) (multCoeff C) (multCoeff A) X d p lo t := by
  rw [rect,compress ha (fun i => ∑ y ∈ C, observe X d p lo t (i*times y)),slab,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [compress (Subset.rfl : C.image times ⊆ C.image times)
    (fun j => observe X d p lo t (i*j)),mul_sum,mul_sum]
  apply sum_congr rfl
  intro j _
  have hb : (MX53.B:ℂ) ≠ 0 := by norm_num [MX53.B]
  unfold observe multCoeff
  split
  · field_simp
  simp

structure Box (H M N : ℕ) (A C : Finset Two) : Prop where
  m : 0 < M
  n : 0 < N
  cap : 6*M*N ≤ H^3
  first : A.image times ⊆ Icc M (2*M)
  second : C.image times ⊆ Icc 1 (2*N)
  ra : admissible H A
  rc : admissible H C

theorem box74 (W : Weil42) (a : MX53.Room H) (hs : MX50.Divs H) (b : Box H M N A C)
    (win : Window H M N d r) (hp : Sieve X d r P) (hc : X.Coprime d) (lo t : ℕ) :
    (∑ p ∈ P, ‖rect A C X d p lo t‖) ≤ MX53.B^2 * fee H M N d r := by
  have hb : Block H M N (C.image times) := ⟨b.m,b.n,b.cap,b.second,fun _ h => hit b.rc h⟩
  have he := slab74 W a hs hb win hp hc (fun n _ => coeff_le a b.rc n)
    (fun m _ => coeff_le a b.ra m) (clear_coeff b.ra M) lo t
  have h0 : 0 ≤ MX53.B := by unfold MX53.B;positivity
  apply le_trans _ (mul_le_mul_of_nonneg_left he (sq_nonneg MX53.B))
  rw [mul_sum]
  apply sum_le_sum
  intro p _
  rw [to_slab b.first,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg h0]

end MX74
