import Size54
import Weight54
import Parameters54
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
open MX52 MX52A

def Can (H : ℕ) := ∀ n Q : ℕ, 0 < Q → 5*Q < n → n ≤ 25*H → Stage H n Q
structure Context (H i d X : ℕ) : Prop where
  ok : Room H
  geom : Nonempty (Frame H i d)
  idx : i ∈ indices H
  lo : H ≤ X
  hi : X < 2*H
  divs : Divs H
  reg : Regular H
  fine : Tight H
  ready : Can H
  weil : Spec.Weil42
  prep : Prep H MX52.order
def modes54 (H i d : ℕ) := (frequencies (firstCut H i d)).erase 0
theorem mode54 {h : ℤ} (hh : h ∈ modes54 H i d) :
    0 < h.natAbs ∧ h.natAbs ≤ firstCut H i d := by
  obtain ⟨hne,hm⟩ := mem_erase.mp hh
  have := mem_Icc.mp hm
  omega
def onePair (H i d : ℕ) :=
  ((M H i).n:ℝ)/(Qs d).n^2 * (T H^5*√(5*(N H i).n))

theorem one_row (c : Context H i d X) {x y : Two} (hx : x ∈ (cell H i hw X κ).image inn)
    (hy : y ∈ (cell H i hw X κ).image inn) {h : ℤ} (hh : h ∈ modes54 H i d) :
    ‖∑ q ∈ block (Qs d).n, row (Qs d) (M H i) (times y) (times x) X h q‖ ≤ onePair H i d := by
  obtain ⟨f⟩ := c.geom
  have hn := in_size f c.ok hx
  have hm := in_size f c.ok hy
  have hc := (live hx).2
  have z : (times x).Coprime (-h*(X:ℤ)).natAbs := by
    rw [Int.natAbs_mul,Int.natAbs_neg,Int.natAbs_natCast]
    exact Nat.coprime_mul_iff_right.mpr ⟨short_cp (live hx).1 hc.2.1 (mode54 hh).1
      ((mode54 hh).2.trans f.first_info.2.2.2.1),hc.1⟩
  have ht : B ≤ T H := by
    have hL := c.ok.mul
    apply le_trans _ c.ok.drift
    have hb := MX53.bp
    exact le_trans (by nlinarith : B ≤ logScale H) (le_self_pow₀ c.ok.oneL (by decide))
  have hs := all_scales f c.ok
  have hu : (1+log ↑(5*(Qs d).n))^2 ≤ T H :=
    (log_room c.ok (show 5*(Qs d).n ≤ 25*H by omega)).trans
      ((pow_le_pow_right₀ c.ok.oneL (by decide : 4 ≤ 400)).trans c.ok.drift)
  have he := weighted c.weil (c.ready _ _ (Qs d).pos hn.1 hn.2.2) hn.1 (Qs d).pos z
    ((inn_tau f hx).trans ht) (Nat.zero_lt_one.trans (live hy).1) ((inn_tau f hy).trans ht)
    hu (actual_test f c.idx c.fine c.reg c.hi hx (mode54 hh).2)
  have hr (q : ℕ) (h₁ : q ∈ block (Qs d).n) :=
    row_identity (Qs d) (M H i) f.location.1 (digits f h₁).1
      ((digits f h₁).2.2.trans_lt hn.1) (times y) X h
  rw [sum_congr rfl hr,←mul_sum,norm_mul,norm_div,norm_pow,Complex.norm_natCast,Complex.norm_natCast]
  unfold onePair
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply he.trans
  have hT := tlarge c.ok
  gcongr
  exact_mod_cast hn.2.1

end MX54
