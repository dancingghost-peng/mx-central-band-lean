import Twist23
import Power19
open Finset
open MeasureTheory Real FourierTransform
open scoped FourierTransform ContDiff
noncomputable section
namespace MX19
set_option autoImplicit false
set_option maxHeartbeats 2200000
open MX18
open scoped SchwartzMap RealInnerProductSpace


def spent23 (p : Test) (M : ℝ) (m : ℕ) (w : Plane) :=
  allowance M m w * ∫ t : ℝ, poly23 p m w t

theorem joint_price (p : Test) {M : ℝ} (hM : 0 ≤ M) (m : ℕ) :
    Integrable (spent23 p M m) ∧
    (∫ w : Plane, spent23 p M m w) ≤ M*(∫ w : Plane, snow w)*(4^m*lineMass p m) := by
  have hc : Continuous (fun z : Plane × ℝ => poly23 p m z.1 z.2) := by
    simp only [poly23,mod_fourier]
    have hf : Continuous (𝓕 p.f) := (𝓕 p.sch).continuous
    have h₀ : Continuous (fun z : Plane × ℝ => z.1 0) :=
      (EuclideanSpace.proj (𝕜:=ℝ) (ι:=Fin 2) 0).continuous.comp continuous_fst
    have h₁ : Continuous (fun z : Plane × ℝ => z.1 1) :=
      (EuclideanSpace.proj (𝕜:=ℝ) (ι:=Fin 2) 1).continuous.comp continuous_fst
    exact (hf.comp (continuous_snd.sub h₀)).norm.mul
      (((continuous_const.add continuous_snd.abs).add
        ((continuous_const.mul h₁).add continuous_snd).abs).pow m)
  let B := 4^m*lineMass p m
  have hu (w : Plane) : spent23 p M m w ≤ allowance M m w*(1+‖w‖)^m*B := by
    rw [spent23,mul_assoc,mul_comm _ B]
    exact mul_le_mul_of_nonneg_left (poly_int p m w).2 (by unfold allowance; positivity)
  have hi := (param_mass M m).1.mul_const B
  have hj : Integrable (spent23 p M m) := by
    apply hi.mono'
    · have he : Continuous (allowance M m) := by
        exact continuous_const.div ((continuous_const.add continuous_norm).pow _) (fun _ => by positivity)
      exact he.aestronglyMeasurable.mul
        (hc.stronglyMeasurable.integral_prod_right' (ν:=volume)).aestronglyMeasurable
    filter_upwards with w
    have hn : 0 ≤ spent23 p M m w := by
      apply mul_nonneg (by unfold allowance; positivity)
      exact integral_nonneg fun t => by unfold poly23; positivity
    rw [Real.norm_eq_abs,abs_of_nonneg hn]
    exact hu w
  refine ⟨hj,(integral_mono hj hi hu).trans ?_⟩
  rw [integral_mul_const,(param_mass M m).2]

/-- The fee before any l-tail saving. The same small exponent e
covers each increase of the h- and l-cutoff. -/
theorem widened23 {t z b v : ℝ} (box : Box t z b v) (f u d l e : ℝ)
    (hf : f = z+b-1/2) (he : 0 ≤ e) (hd : 0 ≤ d) (hd' : d ≤ f+z+e)
    (hl : l ≤ f+z+e) (hu : u ≤ 2*f+2*e) (hc : u ≤ f+e+max (d-z) 0) :
    (u+l)/2 - b + (7/64)*max (2*(f+z)-d-l) 0 +
      max (1/4-z) 0 + max ((u+max l (f+d)-2*z)/2) 0 ≤ -61/6400 + 3*e := by
  have hp : 0 ≤ f := by linarith [(lengths box).2.1]
  have hz : 0 ≤ z := by linarith [box.loJ]
  let D := min d (f+z)
  let L := min l (f+z)
  have hD : d ≤ D+e := by unfold D; rw [← min_add_add_right]; exact le_min (by linarith) hd'
  have hL : l ≤ L+e := by unfold L; rw [← min_add_add_right]; exact le_min (by linarith) hl
  have h₁ : max (d-z) 0 ≤ max (D-z) 0 + e :=
    max_le (by linarith [le_max_left (D-z) 0]) (by linarith [le_max_right (D-z) 0])
  have hb := power19 box f (u-2*e) D L hf (le_min hd (by linarith))
    (min_le_right _ _) (by linarith) (by linarith)
  rw [spectralExponent,max_eq_right (show L-(f+z) ≤ 0 by
    exact sub_nonpos.mpr (min_le_right _ _))] at hb
  have h₂ : max (2*(f+z)-d-l) 0 ≤ max (2*(f+z)-D-L) 0 :=
    max_le_max (by linarith [show D ≤ d from min_le_left _ _,show L ≤ l from min_le_left _ _]) le_rfl
  have h₃ : max l (f+d) ≤ max L (f+D) + e :=
    max_le (by linarith [le_max_left L (f+D)]) (by linarith [le_max_right L (f+D)])
  have h₄ : max ((u+max l (f+d)-2*z)/2) 0 ≤
      max ((u-2*e+max L (f+D)-2*z)/2) 0 + 3*e/2 :=
    max_le (by linarith [le_max_left ((u-2*e+max L (f+D)-2*z)/2) 0])
      (by linarith [le_max_right ((u-2*e+max L (f+D)-2*z)/2) 0])
  linarith only [hL,h₂,h₄,hb]
end MX19
