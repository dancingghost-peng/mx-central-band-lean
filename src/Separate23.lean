import Param23
open Finset
open MeasureTheory Real FourierTransform
open scoped FourierTransform ContDiff
noncomputable section
namespace MX19
set_option autoImplicit false
set_option maxHeartbeats 2200000
open MX18

open scoped SchwartzMap RealInnerProductSpace

def triple23 (D S E : Finset ℕ) (F : Sheet) (G : ℕ → ℕ → ℕ → ℂ) :=
  ∑ d ∈ D, ∑ l ∈ S, ∑ c ∈ E, G d l c * F d (pt (Real.log c) (Real.log l))
def term23 (F : Sheet) (G : ℕ → ℕ → ℕ → ℂ) (d l c : ℕ) (w : Plane) :=
  G d l c * (𝓕 (F d) w * osc23 (w 0) (Real.log c) * osc23 (w 1) (Real.log l))

theorem split_three (D S E : Finset ℕ) (F : Sheet) (G : ℕ → ℕ → ℕ → ℂ) :
    triple23 D S E F G =
      ∫ w : Plane, ∑ d ∈ D, ∑ l ∈ S, ∑ c ∈ E, term23 F G d l c w := by
  have hi (d l c : ℕ) : Integrable (term23 F G d l c) :=
    (plane_int (F d) (Real.log c) (Real.log l)).const_mul _
  rw [integral_finsetSum _ (fun d _ => integrable_finsetSum _ (fun l _ =>
    integrable_finsetSum _ (fun c _ => hi d l c)))]
  apply sum_congr rfl
  intro d _
  rw [integral_finsetSum _ (fun l _ => integrable_finsetSum _ (fun c _ => hi d l c))]
  apply sum_congr rfl
  intro l _
  rw [integral_finsetSum _ (fun c _ => hi d l c)]
  exact sum_congr rfl fun c _ => by rw [plane_inv]; unfold term23; rw [integral_const_mul]

def entry23 (q X : ℕ) (sgn : ℤ) (a : ℕ → ℂ) (φ : Test) (d l c : ℕ) :=
  if 0 < c ∧ q ∣ c then star (a l) * (klSigned sgn (X*d) l c / c) * φ.f (Real.log c) else 0

def atom23 (q X : ℕ) (sgn : ℤ) (D S : Finset ℕ) (F : Sheet)
    (a : ℕ → ℂ) (φ : Test) (m : ℕ) (w : Plane) :=
  seven q X sgn D S (unitCol F (physical D F (m+3)) m w)
    (rightTwist a (w 1)) (modulate φ (w 0))

theorem separate23 (q X : ℕ) (sgn : ℤ) (D S E : Finset ℕ) (F : Sheet)
    (a : ℕ → ℂ) (φ : Test) (m : ℕ)
    (out : ∀ c ∉ E, 0 < c → q ∣ c → φ.f (Real.log c) = 0) :
    triple23 D S E F (entry23 q X sgn a φ) =
      ∫ w : Plane, (allowance (physical D F (m+3)) m w:ℂ) *
        atom23 q X sgn D S F a φ m w := by
  rw [split_three]
  apply integral_congr_ae
  filter_upwards with w
  unfold atom23 seven contract
  rw [mul_sum]
  apply sum_congr rfl
  intro d _
  rw [mul_sum]
  apply sum_congr rfl
  intro l _
  rw [modWeight,tsum_eq_sum (s:=E)]
  · rw [mul_sum,mul_sum]
    apply sum_congr rfl
    intro c _
    simp only [term23,entry23,rightTwist,star_mul,star_star,modulate]
    split
    · rw [← allow_cancel F (physical_ge D F (m+3)).1 m w d]
      ring
    · ring
  · intro c hc
    split
    · rename_i h
      simp [modulate,out _ hc h.1 h.2]
    · rfl
end MX19
