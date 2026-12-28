import Prime54
open Finset Filter
noncomputable section
namespace MX54
open MX MX18 MX19 MX19.Estimate MX48 MX49 MX50 MX53
open scoped FourierTransform ContDiff Classical
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 12000
open Real
variable {H W X i d v Z : ℕ} {hw : 0 < W} {κ : Key}

theorem log_room (a : Room H) (hz : Z ≤ 25*H) : (1+log Z)^2 ≤ (logScale H)^4 := by
  by_cases h : Z=0
  · simpa [h] using (one_le_pow₀ a.oneL (n:=4))
  have hp : (1:ℝ) ≤ Z := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr h)
  rw [show (4:ℕ)=2*2 by decide,pow_mul]
  exact pow_le_pow_left₀ (by linarith [log_nonneg hp])
    ((add_le_add le_rfl (log_le_log (by linarith : 0 < (Z:ℝ))
      (by exact_mod_cast hz : (Z:ℝ) ≤ 25*H))).trans a.scale) 2

theorem local_sums (sw : PrimeSW H) (a : Room H) (hE : 0 < X*v) (he : X*v ≤ 50*H^2)
    (hz : 5*(N H i).n ≤ 25*H) :
    Local (cell H i hw X κ) v (5*(N H i).n) ((logScale H)^400) := by
  intro d hd hu χ hχ
  let S := allowed H i hw X κ v
  let Z := 5*(N H i).n
  let F := Icc 1 Z
  have hm (t : Two) (ht : t ∈ S) : leftPair t ∈ F ×ˢ F := by
    obtain ⟨hx,_⟩ := mem_filter.mp ht
    obtain ⟨hk,hj,_,hn⟩ := inn_info hx
    have hp : 0 < t.1 := Nat.zero_lt_one.trans hk.1
    have hq : 0 < t.2 := Nat.zero_lt_one.trans hj.1
    have hm : times t ≤ Z := by unfold Z;omega
    have hr : 0 < t.2 / t.2.minFac :=
      Nat.div_pos (Nat.le_of_dvd hq (Nat.minFac_dvd _)) (Nat.minFac_pos _)
    exact mem_product.mpr ⟨mem_Icc.mpr ⟨hp,(Nat.le_mul_of_pos_right _ hq).trans hm⟩,
      mem_Icc.mpr ⟨hr,(Nat.div_le_self ..).trans ((Nat.le_mul_of_pos_left _ hp).trans hm)⟩⟩
  rw [value,← sum_filter]
  change ‖∑ t ∈ S, χ (times t)‖ ≤ _
  rw [←sum_fiberwise_of_maps_to (g:=leftPair) hm]
  apply (norm_sum_le _ _).trans
  apply (sum_le_sum fun b _ => piece (i:=i) (hw:=hw) (κ:=κ) sw a hE he hz hd hu hχ b).trans
  rw [←mul_sum,sum_product]
  simp only [←mul_sum,←sum_mul]
  have h := harmonic_le_one_add_log Z
  simp only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] at h
  have hl := a.pos
  rw [←sq]
  apply (mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (sum_nonneg fun _ _ => by positivity)
    h 2).trans (log_room a hz)) (by positivity : 0 ≤ 5*((N H i).n:ℝ)/(logScale H)^404)).trans
  push_cast
  exact le_of_eq (by field_simp)

end MX54
