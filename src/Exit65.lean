import Main55
open Finset Filter
noncomputable section
namespace MX65
open MX MX19 MX19.Estimate MX19.Estimate.Spec MX48 MX49 MX50 MX53 MX54 MX55 Real
open scoped Classical Topology
set_option autoImplicit false
set_option maxHeartbeats 3000000

def bill (H : ℕ) (b : ℝ) := 2+2*|b*log (logScale H)|/log 2

theorem band_bill (H X : ℕ) (b : ℝ) :
    ((bands (moduli H X b)).card : ℝ) ≤ bill H b := by
  let S := bands (moduli H X b)
  have h₂ : 0 < log 2 := log_pos (by norm_num)
  have edge (k : ℕ) (hk : k ∈ S) :
      logScale H / 2 - |b*log (logScale H)| - log 2 ≤ (k:ℝ)*log 2 ∧
      (k:ℝ)*log 2 ≤ logScale H / 2 + |b*log (logScale H)| := by
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hk
    have ha := moduli_gt H X b q hq
    have hz : 1 ≤ (q:ℝ) := by exact_mod_cast ha.le
    have hh := abs_le.mp ((mem_filter.mp hq).2.1 : Thin H b q)
    have ht := le_abs_self (b*log (logScale H))
    rw [← natFloor_logb_natCast]
    push_cast
    have hr := Nat.floor_le (logb_nonneg (by norm_num : (1:ℝ)<2) hz)
    have hl := Nat.lt_floor_add_one (logb 2 q)
    rw [logb] at hr hl ⊢
    have h₁ := (le_div_iff₀ h₂).mp hr
    have h₃ := (div_lt_iff₀ h₂).mp hl
    constructor <;> linarith
  change (S.card:ℝ) ≤ _
  rcases S.eq_empty_or_nonempty with h|h
  · rw [h,card_empty,Nat.cast_zero];unfold bill;positivity
  have hs : S ⊆ Icc (S.min' h) (S.max' h) :=
    fun k hk => mem_Icc.mpr ⟨min'_le _ k hk,le_max' _ k hk⟩
  apply (Nat.cast_le.mpr (card_le_card hs)).trans
  have he := S.min'_le _ (S.max'_mem h)
  rw [Nat.card_Icc,Nat.cast_sub (by omega),Nat.cast_add,Nat.cast_one,bill]
  rw [← sub_le_iff_le_add',le_div_iff₀ h₂]
  linarith [(edge _ (S.min'_mem h)).1,(edge _ (S.max'_mem h)).2]

def charge (H X t j q : ℕ) : ℝ :=
  if j=3 then ‖upperSeven H X t q‖ else |early (fixed H) X t (4+j) q|

def bandInput (b C : ℝ) :=
  ∀ᶠ H : ℕ in atTop, ∀ X, H ≤ X → X < 2*H → ∀ t ∈ Icc (H/3) (H/2),
    ∀ j ∈ range 7, ∀ d ∈ bands (moduli H X b),
    (∑ q ∈ band (moduli H X b) d, charge H X t j q) ≤
      C*H/((logScale H)^2*saving H)/bill H b

theorem price65 {b C : ℝ} (hc : 0 ≤ C) (hi : bandInput b C) :
    ∀ᶠ H : ℕ in atTop, ∀ X, H ≤ X → X < 2*H →
      highPrice H X b ≤ 7*(C*H/((logScale H)^2*saving H)) := by
  filter_upwards [hi,room53] with H h a
  intro X hx hX
  have hl := a.pos
  have hs : 0 < saving H := by unfold saving;positivity
  have hp : 0 < bill H b := by unfold bill;positivity
  apply max'_le
  intro y hy
  rcases mem_insert.mp hy with rfl|h'
  · positivity
  obtain ⟨t,ht,rfl⟩ := mem_image.mp h'
  let Q := moduli H X b
  let R := C*H/((logScale H)^2*saving H)
  have hR : 0 ≤ R := by unfold R;positivity
  have hj (j : ℕ) (hk : j ∈ range 7) : ∑ q ∈ Q, charge H X t j q ≤ R := by
    rw [←sum_fiberwise_of_maps_to (s:=Q) (t:=bands Q) (g:=Nat.log 2)
      (fun q hq => mem_image_of_mem _ hq)]
    apply (sum_le_sum (fun d hd => h X hx hX t ht j hk d hd)).trans
    rw [sum_const,nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right (band_bill H X b) (div_nonneg hR hp.le)).trans
      (le_of_eq (mul_div_cancel₀ _ hp.ne'))
  have hsum := sum_le_sum hj
  rw [sum_const,card_range,nsmul_eq_mul] at hsum
  norm_num only [Nat.cast_ofNat] at hsum
  apply le_trans _ hsum
  apply sum_le_sum
  intro j hj
  by_cases h₃ : j = 3 <;> simp [charge,h₃,sevenLarge,cost,Q]

theorem exit65 (L : Foundations43) (A : Arithmetic47) (R : References42)
    (ls : LS) (p : PrimeIntervals)
    {base b η C : ℝ} (hb : 0 < base) (hd : 0 < η) (φ : ℝ → ℝ)
    (flat : ∀ y, |y - 1/2| ≤ η → φ y = 1/2)
    (hc : 0 ≤ C) (hi : bandInput b C)
    (X : ℕ → ℕ) (hx : ∀ᶠ H in atTop, H ≤ X H ∧ X H < 2*H)
    (mask : ℕ → ℕ → ℝ) (bad : ℕ → ℕ → Prop) [∀ H, DecidablePred (bad H)]
    (hm : ∀ H q, |mask H q| ≤ 1) :
    Tendsto (fun H => original H (X H) (moduli H (X H) b)
      (coeff (mask H) (bad H)) (singular base (X H)) φ) atTop (𝓝 0) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have ht := (saving_infty.const_div_atTop (252*C/base)).add (final_zero base)
  rw [zero_add] at ht
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ ht
  filter_upwards [original_high (b:=b) L A R ls p hb hd φ flat, price65 hc hi,hx,room53]
    with H h hp hu a
  rw [sub_zero,Real.norm_eq_abs]
  apply (h _ hu.1 hu.2 _ (bad H) (hm H)).trans
  have hH : 0 < H := by have := a.big; omega
  have hl := a.pos
  have hs : 0 < saving H := by unfold saving;positivity
  apply add_le_add_left
  apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hp _ hu.1 hu.2) (by norm_num : (0:ℝ) ≤ 36))
    (sq_nonneg _)) (by positivity : 0 ≤ base*H)).trans
  apply le_of_eq
  field_simp
  ring
end MX65
