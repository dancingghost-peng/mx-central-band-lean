import Budget49
import Count49
open Finset Filter
noncomputable section
namespace MX49
open MX MX19 MX18 MX48
open scoped Classical ContDiff
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
variable {H i X R U j v : ℕ} {r : ℤ} {e : ℤ × ℕ}
open MX19.Estimate MX19.Estimate.Spec MX19.Bands23 MX19.Track23
open Real
namespace Tile
variable (a : Tile H i X R U j v r e) {d n m : ℕ} {b : ℝ}

theorem density {h z f u j' D B : ℝ} (hh : 1 < h) (hu : 0 ≤ u)
    (hc : 8*u ≤ h^(f+δ/2)) (hj : h^(z-δ/2) ≤ j')
    (hd : D ≤ 2*u*(2*h^B/j'+1)) : D ≤ h^(f+δ+max (B-z) 0) := by
  have hh' : 0 < h := by linarith
  have he : 0 < δ := by unfold δ; norm_num
  let g := h^(max (B-z) 0+δ/2)
  have hg : 1 ≤ g := one_le_rpow hh.le (add_nonneg (le_max_right _ _) (by positivity))
  have hy : h^B/j' ≤ g := by
    rw [div_le_iff₀ (lt_of_lt_of_le (by positivity) hj)]
    apply le_trans _ (mul_le_mul_of_nonneg_left hj (zero_le_one.trans hg))
    unfold g
    rw [← rpow_add hh']
    exact rpow_le_rpow_of_exponent_le hh.le (by linarith [le_max_left (B-z) 0])
  apply hd.trans
  calc
    _ ≤ (8*u)*g := by rw [mul_div_assoc]; nlinarith [mul_le_mul_of_nonneg_left hy hu,mul_le_mul_of_nonneg_left hg hu]
    _ ≤ h^(f+δ/2)*g := mul_le_mul_of_nonneg_right hc (zero_le_one.trans hg)
    _ = _ := by unfold g; rw [← rpow_add hh']; congr 1; ring

def price (p : Lengths H i X d U j v n r b) (hm : m ≤ n) :
    Sizes (dets U j v e) H (j*v) r.natAbs (J H i) ((C H i j v)^2/X) 1
      (2^m) (2^e.2) b δ := by
  have hh : (1:ℝ) < H := by exact_mod_cast p.hh
  have hp := zero_lt_one.trans hh
  have he : 0 < δ := by unfold δ; norm_num
  have h₀ : 0 < (dets U j v e).card := card_pos.mpr a.nonempty
  let B := logb H ((2:ℝ)^e.2)
  have hy : (H:ℝ)^B = 2^e.2 := rpow_logb hp hh.ne' (by positivity)
  have hz : (H:ℝ)^(p.z-δ/2) ≤ (j:ℝ) := p.base.trans (by exact_mod_cast a.left.span.2.1)
  refine ⟨p.t,p.z,p.w,logb H (dets U j v e).card,B,logb H ((2:ℝ)^m),
    p.box,he.le,logb_nonneg hh (one_le_pow₀ (by norm_num)),?_,?_,?_,?_,?_,?_,p.rad,?_,
    (rpow_logb hp hh.ne' (by positivity)).symm,hy.symm,by positivity,by simpa using p.main⟩
  · exact (logb_le_iff_le_rpow hh (by positivity)).mpr (a.capR.trans p.det)
  · exact (logb_le_iff_le_rpow hh (by positivity)).mpr
      ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hm).trans p.dual)
  · rw [logb_le_iff_le_rpow hh (by positivity)]
    have hs := p.raw
    have hd : ((dets U j v e).card:ℝ) ≤ (2*(U:ℝ))^2 := by exact_mod_cast card_plane
    apply hd.trans
    have hq := pow_le_pow_left₀ (show (0:ℝ) ≤ 2*U by positivity)
      (show 2*(U:ℝ) ≤ (H:ℝ)^(p.z+b-1/2+δ/2) by linarith) 2
    rw [← rpow_mul_natCast hp.le] at hq
    apply hq.trans
    apply rpow_le_rpow_of_exponent_le hh.le
    push_cast
    linarith
  · rw [logb_le_iff_le_rpow hh (by positivity)]
    exact density hh (by positivity) p.raw hz (by rw [hy]; exact a.sparse_real)
  · exact (rpow_le_rpow_of_exponent_le hh.le (by linarith)).trans p.base
  · have h₁ := pow_le_pow_left₀ (by positivity) p.base 2
    rw [← rpow_mul_natCast hp.le] at h₁
    apply le_trans _ (h₁.trans (by exact_mod_cast a.Jbound))
    apply rpow_le_rpow_of_exponent_le hh.le
    push_cast
    linarith
  · rw [rpow_logb hp hh.ne' (by positivity)]
end Tile
end MX49
