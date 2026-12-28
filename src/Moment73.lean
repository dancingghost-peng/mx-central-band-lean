import Fourier73
import Reduce73
open Finset Filter
noncomputable section
namespace MX73
open MX MX19 MX19.Estimate 
open MX48 (moduli bands band oriented Perm undo preserve invert tile low cut rough)
open MX55 (active55 tileSum highTile activeTags size routeB routeT routeW sorted55 perm55)
open MX71 (fits hasSingle)
open scoped FourierTransform Classical
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
variable {H d X q n k j c t : ℕ} {e : MX48.Ax} {x : Four}

open MX72 (keep D centralTags pack okP err)
open MX53 (Room tau tn)
open Real
variable {P V Q : Finset ℕ} {v w : ℕ} {B : ℝ}

namespace Shift
variable {A : Finset ℕ} {M N p r : ℕ}


open MX54 (nearInt)
variable {h : ℕ}
def freq (w : ℕ) := (range w).erase 0
def rate (M w h : ℕ) := ‖amp M w h‖/(2*(M:ℝ)^2)

theorem rev_freq (w : ℕ) :
    (∑ h ∈ freq w, 1/((w-h:ℕ):ℝ)) = ∑ h ∈ freq w, 1/(h:ℝ) := by
  apply sum_bij' (fun i _ => w-i) (fun i _ => w-i)
  all_goals simp only [freq,mem_erase,mem_range]
  · intro i hi;omega
  · intro i hi;omega
  · intro i hi;omega
  · intro i hi;omega
  · intro i hi;simp [show w-(w-i) = i by omega]

theorem near_harm (w : ℕ) :
    (∑ h ∈ freq w, 1/(nearInt w h:ℝ)) ≤ 2*(1+log w) := by
  have ha := harmonic_le_one_add_log w
  simp only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] at ha
  have he : (∑ h ∈ freq w, 1/(h:ℝ)) ≤ 1+log w := by
    simp only [one_div]
    apply le_trans _ ha
    apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => by positivity)
    intro h hh
    simp only [freq,mem_erase,mem_range,mem_Icc] at *
    omega
  apply le_trans (b:=∑ h ∈ freq w, (1/(h:ℝ) + 1/((w-h:ℕ):ℝ)))
  · apply sum_le_sum
    intro h _
    unfold nearInt
    rcases le_total h (w-h) with h1|h2
    · rw [min_eq_left h1];exact le_add_of_nonneg_right (by positivity)
    rw [min_eq_right h2];exact le_add_of_nonneg_left (by positivity)
  rw [sum_add_distrib,rev_freq,←two_mul]
  gcongr

theorem major (hM : 0 < M) (hw : 0 < w) (hh : h ∈ freq w) :
    rate M w h ≤ 1 ∧ rate M w h ≤ 2*(w:ℝ)/M * (1/(nearInt w h:ℝ)) ∧
    nearInt w h * rate M w h ≤ 2*((w:ℝ)/M)^2 * (1/(nearInt w h:ℝ)) := by
  have hd := (distance hw hh).1
  have ha : rate M w h ≤ 1 := by
    rw [rate,div_le_iff₀ (by positivity),one_mul]
    exact (decay M hw hh).trans (min_le_left ..)
  have hb : rate M w h ≤ 2*((w:ℝ)/M)^2/(nearInt w h:ℝ)^2 := by
    rw [rate,div_le_iff₀ (by positivity)]
    apply ((decay M hw hh).trans (min_le_right ..)).trans
    apply le_of_eq; field_simp;ring
  refine ⟨ha,?_,?_⟩
  · rcases le_total (w:ℝ) (M* (nearInt w h:ℝ)) with e|e
    · apply hb.trans
      field_simp
      nlinarith [mul_le_mul_of_nonneg_left e (by positivity : 0 ≤ (w:ℝ))]
    apply ha.trans
    field_simp
    linarith
  apply (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ (nearInt w h:ℝ))).trans
  apply le_of_eq;field_simp

theorem moments (hM : 0 < M) (hw : 0 < w) :
    (∑ h ∈ freq w, rate M w h) ≤ 4*((w:ℝ)/M)*(1+log w) ∧
    (∑ h ∈ freq w, nearInt w h * rate M w h) ≤ 4*((w:ℝ)/M)^2*(1+log w) := by
  constructor
  · apply (sum_le_sum (fun h hh => (major hM hw hh).2.1)).trans
    rw [←mul_sum]
    apply (mul_le_mul_of_nonneg_left (near_harm w) (by positivity :
      0 ≤ 2*(w:ℝ)/M)).trans
    apply le_of_eq;ring
  apply (sum_le_sum (fun h hh => (major hM hw hh).2.2)).trans
  rw [←mul_sum]
  apply (mul_le_mul_of_nonneg_left (near_harm w) (by positivity :
    0 ≤ 2*((w:ℝ)/M)^2)).trans
  apply le_of_eq;ring
end Shift
end MX73
