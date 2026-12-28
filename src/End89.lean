import Apply89
import Front89
open Finset Filter Real
noncomputable section
namespace MX89
open MX MX19 MX48 MX53
open scoped Classical Topology
set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 16000
variable {H X q t l n d m p v i j r k N : ℕ} {Q S : Finset ℕ} {B Z : ℝ}

open MX19.Estimate.Spec

theorem cleared (B : ℝ) (sw : MX79.SW) (abl : MX83.Positive83) (pv : PV) (hb : HB) :
    ∃ K : ℝ, ∀ᶠ H : ℕ in atTop, ∀ X, H ≤ X → X < 2*H →
      MX88.frontPeak H X B ≤ K * fee H := by
  obtain ⟨M,C,law⟩ := pv
  obtain ⟨D,U,hu,h3⟩ := three hb
  refine ⟨3*(64*(2*1))+2*(64*(2*C))+64*U+6*total,?_⟩
  filter_upwards [scale,MX49.small B,front_bound B sw abl] with H a s f
  intro X hx ht
  have h : Range H B := ⟨a,s⟩
  have q := Subset.refl (moduli H X B)
  have g1 := free_price h (by decide : 1≤1) (by decide : 1≤3) (by norm_num : (0:ℝ)≤2*1)
    (two h q first_law)
  have g2 := free_price h (by decide : 1≤2) (by decide : 2≤3)
    (mul_nonneg (by norm_num) law.1) (two h q law)
  have g3 := free_price h (by decide : 1≤3) (by decide : 3≤3) hu (h3 h q)
  refine (f X hx ht M1 M D).trans ?_
  unfold front
  linarith

/-- An error independent of the shift, the sieve mask and the bad-set predicate. -/
theorem uniform (L : Foundations43) (A : MX86.RootInput) (R : References42)
    (ls : MX54.LS) (sw : MX79.SW) (abl : MX83.Positive83) (bt : MX87.Brun87)
    (pv : PV) (hb : HB)
    {base b η : ℝ} (hs : 0 < base) (hd : 0 < η) (φ : ℝ → ℝ)
    (flat : ∀ y, |y - 1/2| ≤ η → φ y = 1/2) :
    ∃ err : ℕ → ℝ, Tendsto err atTop (𝓝 0) ∧ ∀ᶠ H : ℕ in atTop,
      ∀ X, H ≤ X → X < 2*H →
      ∀ (mask : ℕ → ℝ) (bad : ℕ → Prop) [DecidablePred bad], (∀ q, |mask q| ≤ 1) →
      |original H X (moduli H X b) (MX.coeff mask bad) (singular base X) φ| ≤ err H := by
  obtain ⟨K,h⟩ := cleared b sw abl pv hb
  obtain ⟨e,he,hm⟩ := MX88.exit88 (b:=b) L A R ls sw abl bt hs hd φ flat
  refine ⟨fun H => (36*K/base)/logScale H^4 + e H,?_,?_⟩
  · have hv := (((tendsto_pow_atTop (by decide : (4:ℕ) ≠ 0)).comp MX76.grow76).const_div_atTop
      (36*K/base)).add he
    rw [add_zero] at hv
    exact hv
  filter_upwards [hm,h,room53] with H g f a
  intro X hx hu mask bad inst hb'
  have hp : 0 < (H:ℝ) := by have := a.big;positivity
  have hl := a.pos
  refine (g X hx hu mask bad hb').trans ?_
  refine add_le_add ?_ le_rfl
  apply le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (f X hx hu) (by norm_num : (0:ℝ)≤36))
    (sq_nonneg (logScale H))) (by positivity : 0≤base*H))
  apply le_of_eq
  unfold fee
  field_simp

/-- A dyadic parameter H and an arbitrary sequence X H in its shell. -/
theorem mx_zero (L : Foundations43) (A : MX86.RootInput) (R : References42)
    (ls : MX54.LS) (sw : MX79.SW) (abl : MX83.Positive83) (bt : MX87.Brun87)
    (pv : PV) (hb : HB)
    {base b η : ℝ} (hs : 0 < base) (hd : 0 < η) (φ : ℝ → ℝ)
    (flat : ∀ y, |y - 1/2| ≤ η → φ y = 1/2)
    (X : ℕ → ℕ) (shell : ∀ᶠ H in atTop, H ≤ X H ∧ X H < 2*H)
    (mask : ℕ → ℕ → ℝ) (bad : ℕ → ℕ → Prop) [∀ H, DecidablePred (bad H)]
    (bounded : ∀ H q, |mask H q| ≤ 1) :
    Tendsto (fun H => original H (X H) (moduli H (X H) b)
      (MX.coeff (mask H) (bad H)) (singular base (X H)) φ) atTop (𝓝 0) := by
  obtain ⟨e,he,hm⟩ := uniform (b:=b) L A R ls sw abl bt pv hb hs hd φ flat
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ he
  filter_upwards [hm,shell] with H h u
  exact h (X H) u.1 u.2 (mask H) (bad H) (bounded H)
end MX89
#print axioms MX89.cleared
#print axioms MX89.uniform
#print axioms MX89.mx_zero
