import Support85
open Finset Filter
noncomputable section
namespace MX85
open MX MX18 MX19 MX19.Estimate MX48 MX49 MX50
open scoped FourierTransform ContDiff Classical
set_option autoImplicit false
set_option maxHeartbeats 7000000
set_option maxRecDepth 22000
open Real

open MX19.Estimate.Spec MX52A MX52
open MXB72 (TinyDiv deltaH weightSq major major_pos reserve reserve_le offBound)
variable {H W X i d R l t : ℕ} {hw : 0 < W} {κ : Key} {Q : Finset ℕ}
variable {hq : ∀ q ∈ Q, 1 < q} {e : Ax} {δ : Bool} {B : ℝ} {y : Four}


theorem root_le (f : Frame H i d) (a : MX53.Room H) :
    √(weightSq H i d * major H i d) ≤ 2 * MX53.nearCap H i d := by
  have hr : 0 ≤ reserve H i d := by unfold reserve MX50.rate T; positivity
  apply le_trans _ (mul_le_mul_of_nonneg_left (reserve_le a i d) (by norm_num : (0:ℝ) ≤ 2))
  rw [Real.sqrt_le_left (by positivity),major,mul_add,mul_add]
  linarith only [off_room f,zero_room f,tail_room f,sq_nonneg (reserve H i d)]

theorem real_root (w : Weil42) (f : Frame H i d) (a : Align H i e δ) (hr : MX53.Room H)
    (hs : TinyDiv H) (ht : Divs H) (hu : MXB72.Uniform H) (p : Prep H MX52.order)
    (hx : H ≤ X) (hX : X < 2*H) (hy : MX83.Setup H t B e y)
    (l : ℕ) (hw : 0 < W) (κ : Key) (hq : ∀ q ∈ Q, 1 < q) :
    MX84.guardedFee H X e δ l hw κ hq d ≤ 2 * MX84.price H e δ d := by
  let h := MX84.cover H X e δ l hw κ hq d
  let rad := radius H i d 400
  have he : MX84.radius H e δ d = rad := by
    unfold rad radius
    rw [a.n];rfl
  have s := projected a hy X l rad hw κ hq d
  have sm : Smooth h (M H i).test := by
    rw [a.m]
    exact MX84.smooth hq
  have sqb := smooth_square w f hs ht hu p hx hX s (h:=h) rfl rfl sm hw κ hq
  have vol := volume85 s
  rw [a.n,a.k] at vol
  rw [a.m,a.n,a.k] at sqb
  have keys : (((records h rad).image Rec.key).card:ℝ) ≤
      400*MX50.rate H i d*(N H i).n*(K H i).n := by
    rw [a.n,a.k]
    exact (Nat.cast_le.mpr (card_le_card (MX84.outer (h:=h) rad).incl)).trans vol
  have hm : (mult (MX84.cell H X e δ l hw κ):ℝ) ≤ deltaH H := by
    apply Nat.le_floor_iff (by unfold deltaH; positivity) |>.mp
    apply Finset.sup_le
    intro n hn
    obtain ⟨x,hx',rfl⟩ := mem_image.mp hn
    have hh := (MX84.inner_span hx').1.1
    rw [←a.n] at hh
    exact Nat.le_floor (span_tauw f hs (scales f).2 hh _)
  rw [←a.price85 d]
  apply le_trans _ (root_le f hr)
  unfold MX84.guardedFee
  rw [he]
  apply Real.sqrt_le_sqrt
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left sqb (sq_nonneg _)) (Nat.cast_nonneg _)).trans
  rw [weightSq,mul_assoc _ ((deltaH H)^2)]
  exact mul_le_mul keys (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hm 2)
    (major_pos H i d)) (mul_nonneg (sq_nonneg _) (major_pos ..)) (by unfold MX50.rate; positivity)

/-- The actual guarded second square, including the two half boxes and all layers.
Only the classical complete Kloosterman sum bound is external here. -/
theorem guarded85 (w : Weil42) :
    ∀ᶠ H : ℕ in atTop, ∀ {X t d : ℕ} {B : ℝ} {e : Ax} {δ : Bool} {y : Four},
    H ≤ X → X < 2*H → MX83.Setup H t B e y →
    MX83.Lengths H e δ d (MX48.slope y y.u) (MX48.slope y y.j+MX48.slope y y.k) (MX48.slope y y.v) →
    ((H:ℝ)/logScale H^20 < 16*(MX83.size3 e δ:ℝ) ∧ MX83.size3 e δ ≤ H) →
    ∀ (l W : ℕ) (hw : 0 < W) (κ : Key) {Q : Finset ℕ} (hq : ∀ q ∈ Q, 1 < q),
      MX84.guardedFee H X e δ l hw κ hq d ≤ 2 * MX84.price H e δ d := by
  filter_upwards [MX53.room53,MXB72.tinyDiv,MX50.divs,MXB72.uniform,
    MX52A.prep (le_refl MX52.order)] with H hr hs ht hu p
  intro X t d B e δ y hx hX hy hlen hv l W hw κ Q hq
  let g : MX84.Geom84 H (e,δ) d := ⟨_,_,_,hlen,hv.2,hv.1,hr⟩
  obtain ⟨f⟩ := (align H e δ).frame85 g
  exact real_root w f (align H e δ) hr hs ht hu p hx hX hy l hw κ hq

end MX85
