import Root85
open Finset Filter
noncomputable section
namespace MX85
open MX MX18 MX19 MX19.Estimate MX48 MX49 MX50
open scoped FourierTransform ContDiff Classical
set_option autoImplicit false
set_option maxHeartbeats 7000000
set_option maxRecDepth 22000
open Real

open MX19.Estimate.Spec MX83
open MX55 (active55 perm55 size)
open MX48 (moduli_gt)
open MX84 (guard_bill guardedFee zero84 zfee cfee corr_bound extract84)

/-- The complete surviving support can be treated *before* summing over the original
    labels. This conclusion requires neither a large shift theorem nor a spectral basis. -/
theorem each_tag (B : ℝ) (w : Weil42) (ls : MX54.LS) (sw : MX79.SW) :
    ∀ᶠ H : ℕ in atTop, ∀ {X t d : ℕ}, H ≤ X → X < 2*H → t ≤ H/2 →
    d ∈ bands (moduli H X B) → ∀ e ∈ MX78.stayed H t,
      (∑ q∈band (moduli H X B) d, |MX72.unitSum H X t q e|) ≤ size H 11 := by
  have hi : ∀ᶠ H : ℕ in atTop, MX54.Can H := MX54.interpolation
  have hp : MX54.SW := MX54.exclude (MX69.old_intervals (MX83.sw69 sw))
  filter_upwards [guarded85 w,MX80.stages B,MX77.wide.eventually (eventually_ge_atTop B),
    MX49.small B, hp,MX53.room53,hi,MX50.divs,MX54.regular,MX52.tight_eventually,
    MX52A.prep (le_refl MX52.order)] with H bound hstage hb hsmall hsw a hc hdiv hr htight hprep
  intro X t d hx hu ht hd e he
  rcases (active55 H t e).eq_empty_or_nonempty with hem|⟨x,hlive⟩
  · simp only [MX72.unitSum,MX72.keep,hem,filter_empty,sum_empty,mul_zero,abs_zero,sum_const_zero]
    exact (MX76.sizeU a 11).nn
  by_contra! fail
  let pm := (perm55 x).symm
  let e' := oriented e pm
  have hy := setup83 hstage hb he ht hlive
  have h₃ := fun q => exact_cell H X t q e pm
  simp only [h₃] at fail
  obtain ⟨δ,hh⟩ := pick_half _ _ _ _ _ fail
  have hs := lengths83 hsmall hy ht hd δ
  have hv := volume83 hy ht δ
  have hw : 0 < MX50.width H := Nat.ceil_pos.mpr (by have := a.pos; positivity)
  have hm : band (moduli H X B) d ⊆ Icc 1 H :=
    (filter_subset _ _).trans (MX55.small_moduli H X B)
  obtain ⟨l,_,κ,hk,htot⟩ := extract84 a hy hw hx hu ht hm hh
  let i := (e',δ)
  let f : MX84.Geom84 H i d := ⟨_,_,_,hs,hv.2,hv.1,a⟩
  have ctx : MX84.Ctx84 H i d X := ⟨a,⟨f⟩,hx,hu,hdiv,hr,htight,hc,w,hprep⟩
  let hq := moduli_gt H X B
  have hz : cfee H X e' δ l hw κ hq d ≤ MX84.price H e' δ d / 2 :=
    corr_bound (l:=l) ctx hw κ hq
  have hcp : ∀ q ∈ moduli H X B, X.Coprime q := fun _ h => (mem_filter.mp h).2.2.1
  have hg : 3*MX84.price H e' δ d <
      zfee H X e' δ l hw κ hq d + cfee H X e' δ l hw κ hq d + guardedFee H X e' δ l hw κ hq d :=
    guard_bill f a hv.2 hu hq hcp hs.rate hk htot
  have hez : zfee H X e' δ l hw κ hq d ≤ MX84.price H e' δ d / 2 :=
    zero84 ls hsw a hy hv.2 hs.rate hx hu hw κ hq
  have hd' : guardedFee H X e' δ l hw κ hq d ≤ 2*MX84.price H e' δ d :=
    bound hx hu hy hs hv l _ hw κ hq
  linarith only [hg,hz,hez,hd']

theorem stayed85 (B : ℝ) (w : Weil42) (ls : MX54.LS) (sw : MX79.SW) :
    ∀ᶠ H : ℕ in atTop, ∀ {X t d : ℕ}, H ≤ X → X < 2*H → t ≤ H/2 →
    d ∈ bands (moduli H X B) →
    (∑ q∈band (moduli H X B) d, ∑ e∈MX78.stayed H t, |MX72.unitSum H X t q e|) ≤
      size H 3 := by
  filter_upwards [each_tag B w ls sw,MX53.room53] with H ha a
  intro X t d hx hu ht hd
  rw [sum_comm]
  apply (sum_le_sum (ha hx hu ht hd)).trans
  rw [sum_const,nsmul_eq_mul]
  have he := (Nat.cast_le.mpr (card_le_card (stayed_sub H t))).trans (MX55.tag_bound a)
  have hl := a.pos
  apply (mul_le_mul_of_nonneg_right he (show 0 ≤ size H 11 by unfold size;positivity)).trans
  exact le_of_eq (by unfold size;field_simp)

theorem outside85 (B : ℝ) (w : Weil42) (ls : MX54.LS) (sw : MX79.SW) (abl : Positive83) :
    ∀ᶠ H : ℕ in atTop, ∀ {X t d : ℕ}, H ≤ X → X < 2*H → t ≤ H/2 →
    d ∈ bands (moduli H X B) →
    (∑ q∈band (moduli H X B) d, |MX72.signed H X t q (MX78.outside H)|) ≤
      3*MX76.quota H B := by
  filter_upwards [MX84.obstruction84 B w ls sw abl,guarded85 w] with H h hf
  intro X t d hx hu ht hd
  by_contra! fail
  obtain ⟨e,_,pm,y,δ,hy,hs,hv,_,l,_,hw,κ,_,_,_,hg⟩ := h hx hu ht hd fail
  exact hg.not_ge (hf hx hu hy hs hv l _ hw κ (moduli_gt H X B))

end MX85
