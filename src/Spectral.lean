import Kernel
open Finset
noncomputable section
namespace MX18
set_option autoImplicit false
set_option maxHeartbeats 1400000

/-- A finite truncation of the main, P-retaining Maass branch after
Hecke expansion, using real and imaginary parts together. Recombine
the two quadratic forms BEFORE Poisson, preserving the opposite phases. Both sides
use the same eigenbasis, the same weight and the same trace identity. -/
structure Fragment where
  P : ℕ
  r : ℕ
  shift : ℕ
  a : ℤ
  Y : ℝ
  Z : ℝ
  hP : 1 < P
  hr : 0 < r
  ha : 0 < shift
  h1 : P.Coprime r
  h2 : P.Coprime shift
  hy : 0 ≤ Y
  hz : 0 ≤ Z
  forms : Finset ℕ
  w : ℕ → ℝ
  hW : ∀ i ∈ forms, 0 ≤ w i
  eigen : ℕ → ℕ → ℝ
  L : ℝ
  hL : 0 ≤ L
  K : ℕ → ℕ → ℝ
  identity : TraceIdentity forms w eigen L K
  I : Finset ℕ
  U : ℕ → OneBlock P shift (Real.sqrt shift)
  pointTail : ℝ
  weil : K shift shift ≤ pointTail + ∑ j ∈ I, ∑ c ∈ (U j).C, (U j).term c
  S : Finset ℕ
  hs : ∀ d ∈ S, 0 < d ∧ P.Coprime d
  J : Finset ℕ
  B : ∀ d e : ℕ, ℕ → Block P r d e a Y Z
  rows : Finset (ℕ × ℕ)
  re : ℕ × ℕ → ℝ
  im : ℕ × ℕ → ℝ
  support : ∀ p ∈ rows, p.1 ∈ S
  D : ℕ
  divisors : ∀ p ∈ rows, p.1*p.2 ≠ 0 ∧ (p.1*p.2).divisors.card ≤ D
  tails : ℕ → ℕ → ℝ
  poisson : ∀ d ∈ S, ∀ e ∈ S,
    two_rows rows re K d e + two_rows rows im K d e ≤ tails d e + ∑ j ∈ J, (B d e j).geom
  C : ℝ
  diagcost : L * (D * ∑ p ∈ rows, (re p)^2) + L * (D * ∑ p ∈ rows, (im p)^2) + (∑ d ∈ S, ∑ e ∈ S, tails d e) ≤ C*S.card*Y
  blockcost : ∀ d ∈ S, ∀ e ∈ S, ∑ j ∈ J, (B d e j).cost ≤ C

namespace Fragment
variable (p : Fragment)

theorem conj_re (z w : ℂ) : (z * star w).re = z.re*w.re + z.im*w.im := by
  simp [Complex.mul_re, sub_eq_add_neg]

def part (b : Row → ℝ) (i : ℕ) : ℝ := ∑ t ∈ p.rows, b t * p.eigen i (index t)

def joint (i : ℕ) : ℝ := Real.sqrt ((p.part p.re i)^2 + (p.part p.im i)^2)

def value : ℝ :=
  ∑ i ∈ p.forms, p.w i * |p.eigen i p.shift| * |p.joint i|

def bound : ℝ := Real.sqrt (
  (p.L + p.pointTail + (2 * p.shift.divisors.card / (p.P:ℝ)) * (∑ j ∈ p.I, (p.U j).G) * Real.sqrt p.shift) *
  (p.C * (p.S.card*p.Y + (p.S.card:ℝ)^2 / p.P * (p.Y^2+2*p.r*p.Z*p.Y))))

theorem column_trace (b : Row → ℝ) :
    ∑ i ∈ p.forms, p.w i * (p.part b i)^2 ≤
    p.L * collisions p.rows b + ∑ d ∈ p.S, ∑ e ∈ p.S, two_rows p.rows b p.K d e := by
  have hpos : ∀ n ∈ p.rows.image index, 0 < n := by
    intro n hn
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hn
    exact Nat.pos_of_ne_zero (p.divisors t ht).1
  have h := p.identity.apply_form _ hpos (column p.rows b)
  simp_rw [project_linear] at h
  rw [project_kernel p.rows p.S b p.support] at h
  exact h

theorem trace2 : ∑ i ∈ p.forms, p.w i * (p.joint i)^2 ≤
    p.L * collisions p.rows p.re + p.L * collisions p.rows p.im +
    (∑ d ∈ p.S, ∑ e ∈ p.S, p.tails d e) +
    ∑ d ∈ p.S, ∑ e ∈ p.S, ∑ j ∈ p.J, (p.B d e j).geom := by
  have h := add_le_add (p.column_trace p.re) (p.column_trace p.im)
  have hh (i : ℕ) : p.joint i ^ 2 = (p.part p.re i)^2 + (p.part p.im i)^2 :=
    Real.sq_sqrt (by positivity)
  simp_rw [hh, mul_add, sum_add_distrib]
  apply h.trans
  rw [add_add_add_comm, add_assoc (_ + _)]
  apply add_le_add_right
  rw [← sum_add_distrib, ← sum_add_distrib]
  apply sum_le_sum
  intro d hd
  rw [← sum_add_distrib, ← sum_add_distrib]
  exact sum_le_sum fun e he => p.poisson d hd e he

theorem value_le : p.value ≤ p.bound := by
  have ht := (p.identity.point p.ha).trans (add_le_add_right p.weil _)
  rw [← add_assoc] at ht
  have hu := one_trace (Nat.zero_lt_of_lt p.hP) p.ha p.h2 (Real.sqrt_nonneg _) p.I p.U ht
  have hd := (add_le_add_left (add_le_add (diag_bound p.rows p.re p.D p.hL p.divisors) (diag_bound p.rows p.im p.D p.hL p.divisors)) (∑ d ∈ p.S, ∑ e ∈ p.S, p.tails d e)).trans p.diagcost
  have hv := product_trace p.S p.J p.B p.hP p.hr p.h1 p.hs p.hy p.hz p.trace2 hd p.blockcost
  have h := spectral_pair p.forms p.w (fun i => p.eigen i p.shift) p.joint (fun _ => 1)
    p.hW hu (by simpa using hv : ∑ i ∈ p.forms, p.w i * (p.joint i * 1)^2 ≤
      p.C * (p.S.card*p.Y + (p.S.card:ℝ)^2 / p.P * (p.Y^2+2*p.r*p.Z*p.Y)))
  apply Real.le_sqrt_of_sq_le
  simpa [value] using h
end Fragment
end MX18
