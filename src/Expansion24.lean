import Inputs24
import Connect23
import Price23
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

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {X P s r m : ℕ} {sgn : ℤ} {D S : Finset ℕ} {Y Z : ℝ}
variable {F : Sheet} {a : ℕ → ℂ} {φ : Test}
structure Expansion (X P s r : ℕ) (sgn : ℤ) (D S : Finset ℕ) (F : Sheet)
    (a : ℕ → ℂ) (φ : Test) (m : ℕ) (Y Z : ℝ) (μ : Measure Ω) where
  cutoff : ℝ → ℂ
  loc : ∀ d ∈ D, ∀ l ∈ S, Localisation (s*P) (X*d) l φ cutoff
  A : ℝ → Ω → ℕ → ℕ → ℂ
  fee : Plane → ℝ → Ω → ℝ
  entry : ∀ t, ∀ d ∈ D, ∀ l ∈ S,
      geometricSide (s*P) (klSigned sgn) (shiftTest cutoff t) (X*d) l =
        ∫ o, A t o (X*d) l ∂μ
  int : ∀ t, ∀ d ∈ D, ∀ l ∈ S, Integrable (fun o => A t o (X*d) l) μ
  domain : Domain X P s D S Y Z
  ax : ∀ l ∈ S, ‖a l‖ ≤ 1
  sh : Shells μ
  e : Schedule m
  parts : ∀ (w : Plane) (t : ℝ) o, Input X P s r D S Y Z (e.raw w t (sh.j o)) e
    (sh.j o) t (twistL (sheetCol D F m w) X t) (twistR (rightTwist a (w 1)) t)
    (A t o) (fee w t o)
  hm : ∀ w t, AEStronglyMeasurable (fee w t) μ
  ht : ∀ w, AEStronglyMeasurable (fun t => ∫ o, fee w t o ∂μ) volume
  hw : AEStronglyMeasurable (fun w : Plane =>
    ∫ t : ℝ, ‖𝓕 (modulate φ (w 0)).f t‖ * (∫ o, fee w t o ∂μ)) volume

namespace Expansion
variable (d : Expansion X P s r sgn D S F a φ m Y Z μ)
def coeff := d.sh.count*2*(d.e.B*d.e.H)
def K := d.coeff * eight D X P r Y Z
theorem c_nn : 0 ≤ d.coeff := by
  unfold coeff
  have := d.sh.nn
  have := d.e.hh
  have := d.e.hb
  positivity

theorem priced (w : Plane) (t : ℝ) (o : Ω) :
    Branch X D S (twistL (sheetCol D F m w) X t) (twistR (rightTwist a (w 1)) t) (d.A t o)
      (d.fee w t o) ∧ 0 ≤ d.fee w t o ∧
    d.fee w t o ≤ d.sh.price o * ((d.e.B*d.e.H*eight D X P r Y Z)*(freq w t)^m) := by
  have h := (d.parts w t o).make.bound d.domain (d.e.nn t _) (by
    intro i hi
    simp only [twistL,chi,norm_mul,Circle.norm_coe,mul_one]
    exact norm_col D F m w i hi) (by
    intro i hi
    simp only [twistR,rightTwist,chi,norm_mul,norm_star,Circle.norm_coe,osc_norm,mul_one]
    exact d.ax i hi)
  refine ⟨h.1,h.2.1,h.2.2.trans ?_⟩
  rw [← mul_assoc]
  exact (mul_le_mul_of_nonneg_right (d.e.cost w t (d.sh.j o)) (eight_nn D X P r Y Z)).trans
    (le_of_eq (by unfold Shells.price; ring))

theorem payT (w : Plane) (t : ℝ) : Integrable (d.fee w t) μ ∧
    0 ≤ (∫ o, d.fee w t o ∂μ) ∧ (∫ o, d.fee w t o ∂μ) ≤ d.K*(freq w t)^m := by
  let L := (d.e.B*d.e.H*eight D X P r Y Z)*(freq w t)^m
  have hl : 0 ≤ L := mul_nonneg (mul_nonneg (mul_nonneg d.e.hb d.e.hh) (eight_nn ..))
    (pow_nonneg (zero_le_one.trans (freq_ge w t)) _)
  have hi := d.sh.full.1.mul_const L
  have hf : Integrable (d.fee w t) μ := by
    apply hi.mono' (d.hm w t)
    filter_upwards with o
    rw [Real.norm_of_nonneg (d.priced w t o).2.1]
    exact (d.priced w t o).2.2
  refine ⟨hf,integral_nonneg (fun o => (d.priced w t o).2.1),
    (integral_mono hf hi (fun o => (d.priced w t o).2.2)).trans ?_⟩
  rw [integral_mul_const]
  exact (mul_le_mul_of_nonneg_right d.sh.full.2 hl).trans
    (le_of_eq (by unfold L K coeff; ring))
end Expansion

end Estimate
end MX19
