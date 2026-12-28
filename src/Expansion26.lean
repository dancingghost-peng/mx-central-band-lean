import End26
open Finset
open MeasureTheory Real FourierTransform
open scoped FourierTransform ContDiff
noncomputable section
namespace MX19
set_option autoImplicit false
set_option maxHeartbeats 2200000
open MX18
open Filter
open MX
open scoped Classical
namespace Estimate

namespace Spec
variable {q j k : ℕ} {hol : Bool} {ν ε K : ℝ}
def hyper (ν : ℝ) := if ν < 0 then Real.cos (π*Real.sqrt (-ν)) else Real.cosh (π*Real.sqrt ν)
def bkBase (hol : Bool) (k : ℕ) (ν : ℝ) := if hol then 2*π^2 / Real.Gamma k else 2*hyper ν
def drBase (hol : Bool) := if hol then 4*π else (4:ℝ)

theorem hyper_pos (h : -(7/64:ℝ)^2 ≤ ν) : 0 < hyper ν := by
  unfold hyper
  split
  · rename_i hn
    have hu := (Real.sqrt_lt (by linarith : 0 ≤ -ν) (by norm_num : (0:ℝ) ≤ 1/2)).mpr
      (by linarith)
    apply Real.cos_pos_of_mem_Ioo
    constructor
    · exact lt_of_lt_of_le (by have := Real.pi_pos;linarith : -(π/2) < 0) (by positivity)
    · nlinarith [mul_lt_mul_of_pos_left hu Real.pi_pos]
  · exact Real.cosh_pos _

def eligible (j : ℕ) (hol : Bool) (k : ℕ) (ν : ℝ) : Prop :=
  if hol then 2 ≤ k ∧ Even k ∧ (k:ℝ) ≤ 4*2^j
    else -(7/64)^2 ≤ ν ∧ ν ≤ (4*(2:ℝ)^j)^2

theorem scales (h : eligible j hol k ν) :
    0 < bkBase hol k ν ∧ 0 < drWeight hol k ν ∧
      bkBase hol k ν * (if hol then 2/π else 2) * drWeight hol k ν = drBase hol := by
  cases hol
  · have hh : -(7/64:ℝ)^2 ≤ ν := (show _ ∧ _ from h).1
    have hp := hyper_pos hh
    have eq : drWeight false k ν = (hyper ν)⁻¹ := by
      simp only [drWeight,hyper,Bool.false_eq_true,if_false];split_ifs <;> rfl
    rw [eq]
    simp only [bkBase,drBase,Bool.false_eq_true,if_false]
    refine ⟨by positivity,by positivity,?_⟩
    field_simp
    ring
  · have hk : 2 ≤ k := (show _ ∧ _ from h).1
    have hp := Real.Gamma_pos_of_pos (s:=(k:ℝ)) (by exact_mod_cast (by omega : 0 < k))
    simp only [bkBase,drBase,drWeight,if_true]
    refine ⟨by positivity,hp,?_⟩
    field_simp
    ring

theorem align (h : eligible j hol k ν) (x y : ℂ)
    (e : (Real.sqrt (bkBase hol k ν):ℂ)*x = (Real.sqrt (drBase hol):ℂ)*y) :
    x = factor hol * ((Real.sqrt (drWeight hol k ν):ℂ)*y) := by
  obtain ⟨hp,_,eq⟩ := scales h
  have hz : (0:ℝ) ≤ (if hol then 2/π else 2) := by split <;> positivity
  have he : Real.sqrt (drBase hol) =
      Real.sqrt (bkBase hol k ν)*Real.sqrt (if hol then 2/π else 2)*Real.sqrt (drWeight hol k ν) := by
    rw [← eq,Real.sqrt_mul (mul_nonneg hp.le hz),Real.sqrt_mul hp.le]
  apply mul_left_cancel₀ (show (Real.sqrt (bkBase hol k ν):ℂ) ≠ 0 by exact_mod_cast (Real.sqrt_pos.mpr hp).ne')
  rw [e,he,Complex.ofReal_mul,Complex.ofReal_mul,factor]
  ring

/-- Comparison at the common Fourier mode after extracting the
Whittaker or holomorphic radial part. -/
structure FourierBasis (q j : ℕ) (hol : Bool) (K ε : ℝ) where
  f : Forms q
  first : ∀ i ∈ f.I, f.eig i 1 = 1
  k : ℕ → ℕ
  ν : ℕ → ℝ
  I : Finset ℕ
  inc : f.I ⊆ I
  params : ∀ i ∈ I, if hol then 2 ≤ k i ∧ Even (k i) ∧ (k i:ℝ) ≤ 4*2^j
    else -(7/64)^2 ≤ ν i ∧ ν i ≤ (4*(2:ℝ)^j)^2
  r : ℕ → ℕ → ℂ
  expansion : ∀ i ∈ f.I, ∀ n : ℕ, 0 < n →
    (Real.sqrt (bkBase hol (k i) (ν i)):ℂ) * (f.a i * (f.eig i n:ℂ)) =
      (Real.sqrt (drBase hol):ℂ) * ((Real.sqrt n:ℂ)*r i n)
  bound : ∀ i ∈ f.I, ∀ n : ℕ, 0 < n → |f.eig i n| ≤ price K ε n * amp n hol

  prop47 : ∀ (s : Finset ℕ) (v : ℕ → ℂ) (N : ℝ), 1/2 ≤ N →
    (∀ n ∈ s, N < n ∧ (n:ℝ) ≤ 2*N) →
    ∑ i ∈ I, drWeight hol (k i) (ν i) *
      ‖∑ n ∈ s, v n * (Real.sqrt n:ℂ) * r i n‖^2 ≤
      K*((4*(2:ℝ)^j)^2 + N^(1+allowance ε)/q)*∑ n ∈ s, ‖v n‖^2


variable (a : FourierBasis q j hol K ε)
def FourierBasis.basis : Basis q j hol K ε where
  f := a.f
  first := a.first
  k := a.k
  ν := a.ν
  I := a.I
  inc := a.inc
  params := a.params
  r := a.r
  changeOfBasis i hi n hn := align (j:=j) (a.params i (a.inc hi)) _ _ (a.expansion i hi n hn)
  bound := a.bound
  positive i hi := (scales (j:=j) (hol:=hol) (k:=a.k i) (ν:=a.ν i) (a.params i hi)).2.1.le
  prop47 := a.prop47
end Spec

end Estimate
end MX19
