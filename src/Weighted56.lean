import Main56
open Finset Filter
noncomputable section
namespace MX56
open MX MX18 MX19 MX19.Estimate MX48 MX49 MX50
open scoped FourierTransform ContDiff Classical
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 22000
open Real

open MX53 MX54 MX55 MX19.Estimate.Spec
open scoped Topology

/-- The row 7 contribution with independent, fixed coefficients for each tag and modulus. -/
def traceW (H X : ℕ) (b : ℝ) (c : Ax → ℕ → ℝ) (φ : ℝ → ℝ) (i : ℕ) : ℝ :=
  ∑ e ∈ picked H, ∑ q ∈ moduli H X b,
    c e q * (-(1:ℝ)/4 * window H (fun n => row55 H X q n e) i) * φ (log q / gLog H X i)
def weightedW (H X : ℕ) (base b : ℝ) (c : Ax → ℕ → ℝ) (φ : ℝ → ℝ) :=
  (∑ i ∈ range (H/2-H/3), MX.weight H X i * traceW H X b c φ i) / (singular base X*((H:ℝ)/6))

theorem weighted_bound (ls : LS) (p : PrimeIntervals) (w : Weil42)
    {base b η : ℝ} (hb : 0 < base) (hd : 0 < η) (φ : ℝ → ℝ)
    (flat : ∀ y, |y - 1/2| ≤ η → φ y = 1/2) :
    ∀ᶠ H : ℕ in atTop, ∀ X, H ≤ X → X < 2*H →
      ∀ c : Ax → ℕ → ℝ, (∀ e q, |c e q| ≤ 1) →
        |weightedW H X base b c φ| ≤ (18*constant/base)/(logScale H)^6 := by
  filter_upwards [w_table ls p w b,plateau_margin b hd,eventually_ge_atTop 6,room53]
    with H ht margin hH a
  intro X hx hX c hc
  have hp (q : ℕ) (hq : q ∈ moduli H X b) (i : ℕ) (hi : i < H/2-H/3) :
      φ (log q / gLog H X i) = 1/2 := by
    apply flat
    obtain ⟨ha,hb'⟩ := g_range hH hx hX hi
    have h0 : 0 < gLog H X i := by linarith [margin.1]
    have thin : Thin H b q := (mem_filter.mp hq).2.1
    obtain ⟨h1,h2⟩ := abs_le.mp thin
    have he := margin.2.trans (mul_le_mul_of_nonneg_left ha hd.le)
    rw [abs_le, le_sub_iff_add_le, le_div_iff₀ h0, sub_le_iff_le_add, div_le_iff₀ h0]
    constructor <;> linarith
  have hg (k : ℕ) (hk : k ≤ H/2-H/3) : |pref (traceW H X b c φ) k| ≤ constant*size H 8 := by
    have hb' := add_le_add (ht X hx hX (H/3+k) (by omega)) (ht X hx hX (H/3) (by omega))
    apply le_trans (b:=(wSum H X (H/3+k) b+wSum H X (H/3) b)*(1/2))
    swap
    · linarith only [hb']
    unfold MX.pref traceW wSum
    rw [sum_comm,←sum_add_distrib,sum_mul]
    apply (abs_sum_le_sum_abs ..).trans
    apply sum_le_sum
    intro e _
    rw [sum_comm,←sum_add_distrib,sum_mul]
    apply (abs_sum_le_sum_abs ..).trans
    apply sum_le_sum
    intro q hq
    rw [sum_congr rfl (g:=fun i => c e q * (-(1:ℝ)/4 * window H (fun n => row55 H X q n e) i) *
      (1/2)) (fun i hi => by rw [hp q hq i (lt_of_lt_of_le (mem_range.mp hi) hk)]),
      ←sum_mul,←mul_sum,←mul_sum]
    have he : (∑ i ∈ range k, window H (fun n => row55 H X q n e) i) =
        tileSum H X (H/3+k) q e - tileSum H X (H/3) q e :=
      split_window (fun n => row55 H X q n e) H k
    rw [he,mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<1/2),abs_mul]
    exact mul_le_mul_of_nonneg_right ((mul_le_of_le_one_left (abs_nonneg _) (hc e q)).trans
      (abs_sub _ _)) (by norm_num)
  have hh : 0 < (H:ℝ) := by exact_mod_cast (show 0 < H by omega)
  have hs := singular_floor hb X
  have hS := hb.trans_le hs
  have hl := a.pos
  rw [weightedW,abs_div,abs_of_pos (by positivity : 0 < singular base X*((H:ℝ)/6))]
  apply (div_le_div_of_nonneg_right (abel_bound _ _ hg (log_var hH hx hX))
    (by positivity : 0 ≤ singular base X*((H:ℝ)/6))).trans
  apply (div_le_div_of_nonneg_left (by have := constant_pos;unfold size;positivity)
    (by positivity : 0 < base*((H:ℝ)/6)) (mul_le_mul_of_nonneg_right hs (by positivity))).trans
  unfold size
  exact le_of_eq (by field_simp;ring)

theorem w_vanish (ls : LS) (p : PrimeIntervals) (w : Weil42)
    {base b η : ℝ} (hb : 0 < base) (hd : 0 < η) (φ : ℝ → ℝ)
    (flat : ∀ y, |y - 1/2| ≤ η → φ y = 1/2) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ H : ℕ in atTop, ∀ X, H ≤ X → X < 2*H →
      ∀ c : Ax → ℕ → ℝ, (∀ e q, |c e q| ≤ 1) → |weightedW H X base b c φ| < ε := by
  intro ε hε
  have h : Tendsto logScale atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0:ℝ) < 2))
  have hlim : Tendsto (fun H : ℕ => (18*constant/base)/(logScale H)^6) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : 6 ≠ 0)).comp h)
  filter_upwards [weighted_bound ls p w (b:=b) hb hd φ flat,hlim.eventually (gt_mem_nhds hε)]
    with H hb' he
  exact fun X hx hX c hc => (hb' X hx hX c hc).trans_lt he

end MX56
