import Linear53
import Axes53
open Finset Filter
noncomputable section
namespace MX53
open MX MX18 MX19 MX19.Estimate MX48 MX49
open scoped FourierTransform ContDiff Classical
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 18000
open Real MX50 MX52A
variable {H W X i d R : ℕ} {hw : 0 < W} {κ : Key} {Q : Finset ℕ} {hq : ∀ q ∈ Q, 1 < q}

variable {j v U D : ℕ} {r : ℤ}

def fee (H R : ℕ) := (B*(2*(R:ℝ)+1)) * (B * (3*bowl (25*H)+250*(H:ℝ)))
theorem paired_le (f : Frame H i d) (hX : X < 2*H) (hw : 0 < W) (κ : Key)
    (hq : ∀ q ∈ Q, 1 < q) (R : ℕ) :
    ‖paired (cover H i hw X κ hq d) (M H i).test X (fun q u v => near q R u v)‖ ≤ fee H R := by
  let C := cell H i hw X κ
  let h := cover H i hw X κ hq d
  let S := (C.image inn).image times
  have hc : ∀ n ∈ S, 1 < n ∧ n.Coprime X := by
    intro n hn
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hn
    exact ⟨(live ha).1,(live ha).2.1⟩
  have hs : S ⊆ (N H i).span := by
    intro n hn
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hn
    exact (inner_span ha).1.1
  have ha : h.qs ⊆ (Qs d).span := erase_subset _ _
  have hu := linear_total (M H i) (N H i) (Qs d) S h.qs hX (volume f) hc hs ha
  have hb := zero_le_one.trans bp
  unfold paired fee
  apply le_trans _ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu hb) (by positivity))
  rw [mul_sum,mul_sum]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro q hh
  rw [norm_mul]
  apply (mul_le_of_le_one_left (norm_nonneg _) (shape_le (Qs d) q)).trans
  exact one_mod (M H i) h (MX48.smooth hq)
    (fun _ he => Nat.zero_lt_one.trans (live he).1) (fun _ he => inn_tau f he) X R hh

theorem diagonal (f : Frame H i d) (hX : X < 2*H) (hw : 0 < W) (κ : Key)
    (hq : ∀ q ∈ Q, 1 < q) :
    ‖paired (cover H i hw X κ hq d) (M H i).test X (fun _ u v => times u = times v)‖ ≤ fee H 0 := by
  have hh := paired_le f hX hw κ hq 0
  unfold paired at hh ⊢
  simp only [near,mul_zero,add_zero,←le_antisymm_iff] at hh
  exact hh
end MX53
