import Last88
open Finset Filter Real
noncomputable section
namespace MX88
open MX MX19 MX48 MX19.Estimate.Spec
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 4600000
set_option maxRecDepth 22000
variable {H X t n q r i u : ℕ} {B : ℝ}
variable {a x : Vec r}

open scoped Topology

def frontPeak (H X : ℕ) (b : ℝ) :=
  (insert 0 ((Icc (H/3) (H/2)).image
    (fun t => MX86.front H X t (moduli H X b)))).max' (insert_nonempty ..)

theorem peak_le {b : ℝ} (hx : H ≤ X) (hu : X < 2*H) :
    MX86.maximum H X b ≤ frontPeak H X b + E567 b H := by
  unfold MX86.maximum frontPeak
  apply max'_le
  intro z hz
  rcases mem_insert.mp hz with rfl|hh
  · exact add_nonneg (le_max' _ 0 (mem_insert_self ..)) (Epos b H)
  obtain ⟨t,ht,rfl⟩ := mem_image.mp hh
  unfold MX86.total
  refine add_le_add ?_ (ele hx hu (mem_Icc.mp ht).2)
  apply le_max'
  exact mem_insert_of_mem (mem_image_of_mem (fun t => MX86.front H X t (moduli H X b)) ht)

theorem lower_one : ∀ᶠ H : ℕ in atTop, 1 ≤ Labels.lower H := by
  filter_upwards [MX53.room53, MX49.small 0] with H a h
  have hl := a.pos
  have hp : 0 < (H:ℝ) := by have := a.big; positivity
  unfold Labels.lower
  apply Nat.le_floor
  rw [Nat.cast_one, le_div_iff₀ (by positivity : 0 < (logScale H)^20), one_mul]
  apply (log_le_log_iff (by positivity) hp).mp
  rw [Real.log_pow]
  have hh := h.loss
  unfold MX49.ε at hh
  push_cast
  linarith [a.one]

def rem88 (base b : ℝ) (H : ℕ) :=
  (36/base)*(E567 b H * (logScale H)^2 / H) + MX85.remainder base H

theorem rem_zero (L : Foundations43) (A : MX86.RootInput) (R : References42)
    (ls : MX54.LS) (sw : MX79.SW) (bt : MX87.Brun87) (base b : ℝ) :
    Tendsto (rem88 base b) atTop (𝓝 0) := by
  have h := ((limit L A R ls sw bt b).const_mul (36/base)).add (MX85.remainder_zero base)
  rw [mul_zero,add_zero] at h
  exact h

/-- Only the rough one-, two- and three-divisor discrepancies remain explicit. -/
theorem exit88 (L : Foundations43) (A : MX86.RootInput) (R : References42)
    (ls : MX54.LS) (sw : MX79.SW) (abl : MX83.Positive83) (bt : MX87.Brun87)
    {base b η : ℝ} (hb : 0 < base) (hd : 0 < η) (φ : ℝ → ℝ)
    (flat : ∀ y, |y - 1/2| ≤ η → φ y = 1/2) :
    ∃ err : ℕ → ℝ, Tendsto err atTop (𝓝 0) ∧ ∀ᶠ H : ℕ in atTop,
      ∀ X, H ≤ X → X < 2*H →
      ∀ (mask : ℕ → ℝ) (bad : ℕ → Prop) [DecidablePred bad], (∀ q, |mask q| ≤ 1) →
      |original H X (moduli H X b) (coeff mask bad) (singular base X) φ| ≤
        36 * frontPeak H X b * (logScale H)^2 / (base*H) + err H := by
  refine ⟨rem88 base b, rem_zero L A R ls sw bt base b, ?_⟩
  filter_upwards [MX86.exit86 (b:=b) L A R ls sw abl hb hd φ flat, MX53.room53,lower_one] with H h a hl
  intro X hx hu mask bad inst hm
  have hp : 0 < (H:ℝ) := by have := a.big; positivity
  refine (h hl X hx hu mask bad hm).trans ?_
  apply le_trans (add_le_add_left (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (peak_le (b:=b) hx hu) (by norm_num : (0:ℝ)≤36))
    (sq_nonneg (logScale H))) (by positivity : 0 ≤ base*H)) (MX85.remainder base H))
  unfold rem88
  apply le_of_eq
  field_simp
  ring
end MX88
#print axioms MX88.exit88
