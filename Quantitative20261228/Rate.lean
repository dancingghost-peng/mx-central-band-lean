import DirectGap

/- Companion to "Primes in a central band of moduli with a moving residue".
   Build against mx-central-band-lean, commit f38541ce7f9f24980cc1d35a8db3ec17b615b8ed.
   This file adds no analytic assumption. -/
noncomputable section
open Filter Real
open scoped Topology Classical
namespace MXPaper
open MX MX19.Estimate.Spec MX90 MX96 MX48
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 30000

theorem power_cost (c s : ℝ) (hs : 0 < s) :
    Tendsto (fun H : ℕ => (c * (H : ℝ)^(-s)) * saving H) atTop (𝓝 0) := by
  have grow : Tendsto (fun H : ℕ => 2 * (H : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num)
  have h := ((isLittleO_log_rpow_rpow_atTop (1/10 : ℝ) hs).tendsto_div_nhds_zero.comp grow).const_mul (c * (2:ℝ)^s)
  rw [mul_zero] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop 1] with H hH
  have nh : 0 < (H : ℝ) := by exact_mod_cast (show 0 < H by omega)
  simp only [Function.comp_apply, saving, logScale, Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) nh.le,
    Real.rpow_neg nh.le]
  field_simp

theorem logarithmic (c s : ℝ) (hs : 1/10 < s) :
    Tendsto (fun H : ℕ => (c / logScale H ^ s) * saving H) atTop (𝓝 0) := by
  have h := ((tendsto_rpow_neg_atTop (sub_pos.mpr hs)).comp MX76.grow76).const_mul c
  rw [mul_zero] at h
  apply h.congr'
  filter_upwards [MX53.room53] with H a
  simp only [Function.comp_apply, saving, neg_sub, Real.rpow_sub a.pos]
  ring

theorem log_nat (c : ℝ) (s : ℕ) (hs : (1/10 : ℝ) < s) :
    Tendsto (fun H : ℕ => (c / logScale H ^ s) * saving H) atTop (𝓝 0) := by
  simpa only [Real.rpow_natCast] using logarithmic c (s:ℝ) hs

theorem remainder_limit (base : ℝ) :
    Tendsto (fun H : ℕ => MX85.remainder base H * saving H) atTop (𝓝 (252/base)) := by
  have h0 : Tendsto (fun H : ℕ => ((252/base)/saving H) * saving H) atTop (𝓝 (252/base)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [MX53.room53] with H a
    exact (div_mul_cancel₀ _ (Real.rpow_pos_of_pos a.pos _).ne').symm
  have h1 := power_cost (36/base) (27/10000) (by norm_num)
  have h2 := power_cost (36/base) (47/10000) (by norm_num)
  have h3 := power_cost (36/base) (409997/10000) (by norm_num)
  have h4 := power_cost (36/base) (7/10000) (by norm_num)
  have h5 := log_nat (36/base) 18 (by norm_num)
  have h6 := log_nat (36*MX55.C55/base) 6 (by norm_num)
  have h7 := log_nat (36/base) 184 (by norm_num)
  simpa only [MX85.remainder, MX55.finalCost, MX55.cost55, MX54.cost54, MX53.combined,
    MX50.error, MX51.expense, MX52.expense, MX52A.farCost, MX53.expense, MX55.expense55,
    MX55.smallFee, add_mul, add_zero] using
    h0.add ((((((((h1.add h2).add h3).add h4).add h5).add h5).add h6).add h7))

/-- The bound is uniform over all shifts and all real modulus masks.
The limit belongs to the upper envelope, not to the discrepancy. -/
theorem quantitative (D : DeligneStatement) (K : Satake) (gap : MXRelease.CuspGap)
    (f : BK14) (g : BK19) (j : KI) (u : DrReal)
    (weil : Weil42) (zeta : Tail) (ls : Large) (w : Walfisz)
    (abl : MX83.Positive83) (bt : IntervalBT) (pv : MX89.PV) (hb : MX89.HB)
    {base b radius : ℝ} (hs : 0 < base) (hd : 0 < radius) (φ : ℝ → ℝ)
    (flat : ∀ y, |y - 1/2| ≤ radius → φ y = 1/2) :
    ∃ G : ℕ → ℝ, Tendsto G atTop (𝓝 (252/base)) ∧ ∀ᶠ H : ℕ in atTop,
      ∀ X, H ≤ X → X < 2*H →
      ∀ (mask : ℕ → ℝ) (bad : ℕ → Prop) [DecidablePred bad], (∀ q, |mask q| ≤ 1) →
      |original H X (moduli H X b) (MX.coeff mask bad) (singular base X) φ| *
        saving H ≤ G H := by
  have R := MXRelease.classical D K gap f g j u weil zeta
  obtain ⟨s,t⟩ := MX95.has_table R
  let S : MX95.Spectrum := ⟨MX95.build t⟩
  have A := roots (rp D) K
  have V := reference R.read
  have e := MX95.Transfer.MX86.exit86 (b:=b) S A V (sieve ls) (sw w) abl hs hd φ flat
  have r := MX95.Transfer.MX88.max_bound S A V (sieve ls) (sw w) (brun bt) b
  obtain ⟨k,hk⟩ := MX89.cleared b (sw w) abl pv hb
  refine ⟨fun H => ((36*k/base)/logScale H^4)*saving H +
      ((36*MX88.C b/base)/logScale H^(1/2:ℝ))*saving H + MX85.remainder base H*saving H, ?_, ?_⟩
  · simpa only [add_zero, zero_add] using
      ((log_nat (36*k/base) 4 (by norm_num)).add
       (logarithmic (36*MX88.C b/base) (1/2) (by norm_num))).add (remainder_limit base)
  filter_upwards [e,r,hk,MX88.lower_one,MX53.room53] with H E Rb hk' hl a
  intro X hx hu mask bad inst hm
  have hp : 0 < (H:ℝ) := by have := a.big; positivity
  have hL := a.pos
  have ub := (MX88.peak_le (b:=b) hx hu).trans (add_le_add (hk' X hx hu) Rb)
  have hS : 0 ≤ saving H := (Real.rpow_pos_of_pos hL _).le
  rw [← add_mul, ← add_mul]
  apply mul_le_mul_of_nonneg_right _ hS
  apply (E hl X hx hu mask bad hm).trans
  apply add_le_add_left
  apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left ub (by norm_num : (0:ℝ) ≤ 36)) (sq_nonneg _)) (by positivity)).trans
  have hpow : logScale H ^ (5/2:ℝ) = logScale H ^ (2:ℕ) * logScale H ^ (1/2:ℝ) := by
    rw [show (5/2:ℝ) = (2:ℝ)+1/2 by norm_num, Real.rpow_add hL, Real.rpow_two]
  rw [hpow, MX89.fee]
  exact le_of_eq (by field_simp)

end MXPaper
#print axioms MXPaper.quantitative
#check MXPaper.quantitative
