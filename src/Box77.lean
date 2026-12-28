import Small77
open Finset Filter
noncomputable section
namespace MX77
open MX MX19 MX19.Estimate MX19.Estimate.Spec
open MX48 (tile low high Ax oriented Perm moduli bands band)
open MX55 (active55 size)
open MX72 (keep D Central)
open Real
open scoped FourierTransform Classical ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 20000
variable {H d X M N k j U p r t n m l u q v Y R Z w y z W : ℕ}
variable {e : Ax} {x : Four} {B : ℝ} {P Q : Finset ℕ}

open MX74 (slab slab74 observe Window Sieve fee)
open MX73.Shift (Block)
variable {A C : Finset Four} {lo : ℕ}
def rect (A C : Finset Four) (X d p lo t : ℕ) :=
  ∑ x ∈ A, ∑ y ∈ C, observe X d p lo t (Four.prod x * Four.prod y)

theorem to_slab (ha : A.image Four.prod ⊆ Icc M (2*M)) (C : Finset Four) (X d p lo t : ℕ) :
    rect A C X d p lo t =
      (MX53.B:ℂ)^2 * slab M (C.image Four.prod) (multCoeff C) (multCoeff A) X d p lo t := by
  rw [rect,compress ha (fun i => ∑ y ∈ C, observe X d p lo t (i*Four.prod y)),slab,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [compress (Subset.rfl : C.image Four.prod ⊆ C.image Four.prod)
    (fun j => observe X d p lo t (i*j)),mul_sum,mul_sum]
  apply sum_congr rfl
  intro j _
  have hb : (MX53.B:ℂ) ≠ 0 := by norm_num [MX53.B]
  unfold observe multCoeff
  split
  · field_simp
  simp

structure Box (H M N : ℕ) (A C : Finset Four) : Prop where
  m : 0 < M
  n : 0 < N
  cap : 6*M*N ≤ H^3
  first : A.image Four.prod ⊆ Icc M (2*M)
  second : C.image Four.prod ⊆ Icc 1 (2*N)
  ra : admissible H A
  rc : admissible H C

theorem rectBound (W : Weil42) (a : MX53.Room H) (hs : MX50.Divs H) (b : Box H M N A C)
    (win : Window H M N d r) (hp : Sieve X d r P) (hc : X.Coprime d) (lo t : ℕ) :
    (∑ p ∈ P, ‖rect A C X d p lo t‖) ≤ MX53.B^2 * fee H M N d r := by
  have hb : Block H M N (C.image Four.prod) := ⟨b.m,b.n,b.cap,b.second,fun _ h => hit b.rc h⟩
  have he := slab74 W a hs hb win hp hc (fun n _ => coeff_le a b.rc n)
    (fun m _ => coeff_le a b.ra m) (clear_coeff b.ra M) lo t
  have h0 : 0 ≤ MX53.B := by unfold MX53.B;positivity
  apply le_trans _ (mul_le_mul_of_nonneg_left he (sq_nonneg MX53.B))
  rw [mul_sum]
  apply sum_le_sum
  intro p _
  rw [to_slab b.first,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg h0]


end MX77
