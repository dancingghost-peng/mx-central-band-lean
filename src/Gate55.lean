import Large55
import End55
import Margins55
open Finset Filter
noncomputable section
namespace MX55
open MX MX19 MX19.Estimate MX48 MX49 MX50 MX53 MX54
open scoped FourierTransform ContDiff Classical
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000
open Real
variable {H W X i d t n : ℕ} {hw : 0 < W} {Q : Finset ℕ} {b : ℝ}

def sevenLarge (H X t : ℕ) (b : ℝ) := ∑ q ∈ moduli H X b, ‖upperSeven H X t q‖

theorem low_gap (sw : PrimeSW H) (a : Room H) (ht : t ≤ H/2) (X : ℕ) (b : ℝ) :
    |cost (fixed H) X t (moduli H X b) 7 - sevenLarge H X t b| ≤ size H 186 := by
  unfold cost sevenLarge
  rw [←sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  have hl := a.pos
  have he (q : ℕ) (h : q ∈ moduli H X b) :
      abs (|early (fixed H) X t 7 q| - ‖upperSeven H X t q‖) ≤ size H 188/4*(1/(q.totient:ℝ)) := by
    obtain ⟨hp,hu⟩ := mem_Icc.mp (small_moduli H X b h)
    have hx := (mem_filter.mp h).2.2.1
    have hn := abs_norm_sub_norm_le ((early (fixed H) X t 7 q:ℝ):ℂ) (upperSeven H X t q)
    rw [Complex.norm_real,Real.norm_eq_abs] at hn
    exact hn.trans (one_modulus sw a ht hp hu hx)
  apply (sum_le_sum he).trans
  rw [←mul_sum]
  apply (mul_le_mul_of_nonneg_left (sum_phi a (small_moduli H X b))
    (by unfold size;positivity : 0 ≤ size H 188/4)).trans
  exact le_of_eq (by unfold size;field_simp)

theorem actual_seven (p : PrimeIntervals) :
    ∀ᶠ H : ℕ in atTop, ∀ X t, t ≤ H/2 → ∀ b : ℝ,
      |cost (fixed H) X t (moduli H X b) 7 - sevenLarge H X t b| ≤ size H 186 := by
  have he : ∀ᶠ H in atTop, PrimeSW H := exclude p
  filter_upwards [he,room53] with H sw a
  intro X t ht b
  exact low_gap sw a ht X b

def highCharge (H X : ℕ) (b : ℝ) (t : ℕ) :=
  ∑ j ∈ range 7, if j=3 then sevenLarge H X t b else cost (fixed H) X t (moduli H X b) (4+j)
def highPrice (H X : ℕ) (b : ℝ) :=
  (insert 0 ((Icc (H/3) (H/2)).image (highCharge H X b))).max' (insert_nonempty ..)

theorem high_diff (p : PrimeIntervals) :
    ∀ᶠ H : ℕ in atTop, ∀ X b, |price55 H X b - highPrice H X b| ≤ size H 186 := by
  filter_upwards [actual_seven p,room53] with H h a
  intro X b
  have hl := a.pos
  apply prefix_diff _ (charge55 H X b) (highCharge H X b) (by unfold size; positivity)
  intro t ht
  unfold charge55 last7 highCharge
  rw [←sum_sub_distrib,sum_eq_single_of_mem 3 (by decide : 3 ∈ range 7)]
  · rw [if_pos rfl]
    exact h X t (mem_Icc.mp ht).2 b
  intro j _ hj
  rw [if_neg hj,sub_self]

end MX55
