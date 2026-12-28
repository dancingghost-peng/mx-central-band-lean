import Dyadic23
import Pass23
open Finset
open MeasureTheory Real FourierTransform
open scoped FourierTransform ContDiff
noncomputable section
namespace MX19
set_option autoImplicit false
set_option maxHeartbeats 2200000
open MX18

open MX
variable {C : Finset Four} {Q : Finset ℕ}
namespace Track23
variable {b : Strip23} (t : Track23 b)
open Bands23
def retained (a : Bands23) (S : Finset ℕ) (n d k : ℕ) :=
  t.coeff d k 0 + ∑ m ∈ Finset.range (n+1), ∑ l ∈ shells S m,
    a.band.read (l/(2:ℝ)^m) * (t.coeff d k l + t.coeff d k (-(l:ℤ)))

def tail (n m d k : ℕ) :=
  highFee (t.rawTest d k) (k*b.j*b.v:ℕ) (2^n) m *
    (k*b.j*b.v:ℕ) * ∑' i : ℤ, zz i

theorem cut {h : Cover C Q} {N : Finset ℕ} {W : ℕ → ℝ}
    (sm : Sampling23 t.a h N W) (hp : Smooth h t.a.p)
    {R : ℕ} (hr : (R:ℤ)<b.r ∨ b.r < -(R:ℤ))
    (a : Bands23) (n m : ℕ) (S : Finset ℕ) (hs : ∀ l ∈ S, 0 < l)
    (hj : ∀ i ∉ sides S, 2*(2:ℝ)^n ≤ |(i:ℝ)|)
    (d k : ℕ) (hk : k ∈ b.K) (hc : k.Coprime b.r.natAbs) :
    ‖cross23 h t.a.p b.X R N W b.r k b.j t.j' (t.i d) (t.i' d) -
      t.retained a S n d k‖ ≤ t.tail n m d k := by
  rw [t.from_square sm hp hr d k hk hc,retained,← a.split_mask n S hs (t.coeff d k)]
  have hg := Nat.mul_pos (b.hk k hk) b.hj
  have hv := b.hv
  have hr' : 0 < (2:ℝ)^n := by positivity
  apply a.masked n _ (mul_nonneg (fee_nonneg _ (by positivity) hr' m) (by positivity)) _ hj
  intro i hi
  rw [mul_right_comm]
  exact dual_single _ hg hv _ _ hr' m hi

def paid (a : Bands23) (S : Finset ℕ) (m : ℕ) (neg : Bool) :=
  ∑ d ∈ b.D, ∑ l ∈ shells S m, ∑ k ∈ b.K, if k.Coprime b.r.natAbs then
    b.φ.f (Real.log (k*b.P:ℕ)) * a.band.read (l/(2:ℝ)^m) *
      orient neg (t.coeff d k) l else 0

theorem paid_eq {neg : Bool} (a : Bands23) (S : Finset ℕ) (m : ℕ)
    (hs : b.S = shells S m) (hv : b.V = a.band) (hy : b.Y = 2^m) :
    t.paid a S m neg = t.take neg := by
  simp only [paid,take,hs,hv,hy]

def total (f : ℕ → ℕ → ℂ) :=
  ∑ d ∈ b.D, ∑ k ∈ b.K, if k.Coprime b.r.natAbs then
    b.φ.f (Real.log (k*b.P:ℕ)) * f d k else 0

theorem reassemble (a : Bands23) (S : Finset ℕ) (n : ℕ)
    (hs : ∀ l ∈ S, 0 < l)
    (hr : ∀ k ∈ b.K, star (b.φ.f (Real.log (k*b.P:ℕ))) = b.φ.f (Real.log (k*b.P:ℕ))) :
    total (b:=b) (t.retained a S n) = total (b:=b) (fun d k => t.coeff d k 0) +
      ∑ m ∈ Finset.range (n+1), (t.paid a S m false + star (t.paid a S m true)) := by
  simp only [total,paid,retained,star_sum,orient,Bool.false_eq_true,
    if_false,if_true,← sum_add_distrib]
  rw [sum_comm (s:=Finset.range (n+1)),← sum_add_distrib]
  apply sum_congr rfl
  intro d _
  conv_rhs =>
    rhs
    arg 2
    ext i
    rw [sum_comm]
  rw [sum_comm (s:=Finset.range (n+1)),← sum_add_distrib]
  apply sum_congr rfl
  intro k hk
  by_cases hc : k.Coprime b.r.natAbs
  · simp only [if_pos hc,star_mul,star_star,hr k hk,mul_add,mul_sum]
    congr 1
    apply sum_congr rfl
    intro m _
    apply sum_congr rfl
    intro l hl
    have hv := hs l (mem_filter.mp hl).1
    rw [a.read _ (by positivity),star_sub]
    simp only [Complex.star_def,Complex.conj_ofReal]
    ring
  · simp [hc]
end Track23
end MX19
