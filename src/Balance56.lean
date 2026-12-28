import Table56
open Finset Filter
noncomputable section
namespace MX56
open MX MX18 MX19 MX19.Estimate MX48 MX49 MX50
open scoped FourierTransform ContDiff Classical
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 22000
open Real

open MX19.Estimate.Spec
variable {H W X i d R : ℕ} {hw : 0 < W} {κ : Key} {Q : Finset ℕ} {hq : ∀ q ∈ Q, 1 < q}
variable {j v U D : ℕ} {r : ℤ}

open MX53 MX54 MX55
variable {e : Ax} {q t : ℕ}

theorem remaining_routes (he : e ∈ remaining H) {x : Four}
    (hx : x ∈ MX48.tile H e) (hl : Labels.lower H < x.prod) (ht : x.prod ≤ H/2) :
    let y := sorted55 x
    passes y ∧ ¬routeW (MX48.slope y y.j + MX48.slope y y.k) (MX48.slope y y.j) := by
  obtain ⟨ha,hb⟩ := mem_filter.mp he
  refine ⟨(outside_all ha hx hl ht).2,?_⟩
  intro hr
  apply hb
  refine ⟨(perm55 x).symm,sorted55 x,?_⟩
  have hs := rotate (perm55 x).symm hx
  rw [Equiv.symm_symm] at hs
  change sorted55 x ∈ _ at hs
  rw [fixed_key (outside_turn (mem_filter.mp (mem_filter.mp ha).1).2 _)]
  have hprod := perm_prod x
  obtain ⟨hu,ht'⟩ := slopes (by omega) hs
  obtain ⟨u,v,w⟩ := ordered x
  exact ⟨hs,by omega,by omega,hu,ht',u,v,w,hr⟩

def residue7 (H X t q : ℕ) := (-(1:ℝ)/4)*∑ e ∈ remaining H, tileSum H X t q e
def high7 (H X t q : ℕ) := (-(1:ℂ)/4)*∑ e ∈ remaining H, highTile H t X q e

theorem remaining_count (a : Room H) : ((remaining H).card:ℝ) ≤ (logScale H)^8 := by
  unfold remaining
  exact (Nat.cast_le.mpr (card_filter_le ..)).trans (tag_bound a)

theorem one_rest (sw : PrimeSW H) (a : Room H) (ht : t ≤ H/2)
    (hq : 0 < q) (hu : q ≤ H) (hx : X.Coprime q) :
    ‖(residue7 H X t q:ℂ) - high7 H X t q‖ ≤
      size H 188/4 * (1/(q.totient:ℝ)) := by
  rw [residue7,high7,Complex.ofReal_mul,Complex.ofReal_sum,Complex.ofReal_div,
    Complex.ofReal_neg,Complex.ofReal_one,show ((↑(4:ℝ)):ℂ)=4 by norm_num,←mul_sub,
    ←sum_sub_distrib,norm_mul,show ‖-(1:ℂ)/4‖=1/4 by norm_num]
  have hl := a.pos
  apply (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
    (sum_le_sum fun e _ => tile_diff (e:=e) sw a (by omega : t ≤ H) hq hu hx))
      (by norm_num : (0:ℝ) ≤ 1/4)).trans
  rw [sum_const,nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (remaining_count a)
    (by unfold size;positivity : 0 ≤ size H 196/q.totient)) (by norm_num : (0:ℝ) ≤ 1/4)).trans
  have hp : 0 < q.totient := Nat.totient_pos.mpr hq
  unfold size
  exact le_of_eq (by field_simp)


def raw7 (H X t : ℕ) (b : ℝ) := ∑ q ∈ moduli H X b, |residue7 H X t q|
def seven56 (H X t : ℕ) (b : ℝ) := ∑ q ∈ moduli H X b, ‖high7 H X t q‖

theorem remaining_gap (sw : PrimeSW H) (a : Room H) (ht : t ≤ H/2) (X : ℕ) (b : ℝ) :
    |raw7 H X t b - seven56 H X t b| ≤ size H 186 := by
  unfold raw7 seven56
  rw [←sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  have hl := a.pos
  have he (q : ℕ) (h : q ∈ moduli H X b) :
      abs (|residue7 H X t q| - ‖high7 H X t q‖) ≤ size H 188/4*(1/(q.totient:ℝ)) := by
    obtain ⟨hp,hu⟩ := mem_Icc.mp (small_moduli H X b h)
    have hx := (mem_filter.mp h).2.2.1
    have hn := abs_norm_sub_norm_le ((residue7 H X t q:ℝ):ℂ) (high7 H X t q)
    rw [Complex.norm_real,Real.norm_eq_abs] at hn
    exact hn.trans (one_rest sw a ht hp hu hx)
  apply (sum_le_sum he).trans
  rw [←mul_sum]
  apply (mul_le_mul_of_nonneg_left (sum_phi a (small_moduli H X b))
    (by unfold size;positivity : 0 ≤ size H 188/4)).trans
  exact le_of_eq (by unfold size;field_simp)


theorem separate (ht : t ≤ H/2) (X : ℕ) (b : ℝ) :
    |cost (fixed H) X t (moduli H X b) 7 - raw7 H X t b| ≤ wSum H X t b := by
  unfold cost raw7 wSum
  rw [←sum_sub_distrib,sum_comm (s:=picked H)]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro q _
  apply (abs_abs_sub_abs_le _ _).trans
  rw [early_seven ht,residue7,←sum_filter_add_sum_filter_not (activeTags H) (chosenW H) (tileSum H X t q),mul_add]
  unfold remaining picked
  rw [add_sub_cancel_right,mul_sum]
  exact abs_sum_le_sum_abs ..

theorem debit (ls : LS) (p : PrimeIntervals) (w : Weil42) (b : ℝ) :
    ∀ᶠ H : ℕ in atTop, ∀ X, H ≤ X → X < 2*H → ∀ t, t ≤ H/2 →
      |cost (fixed H) X t (moduli H X b) 7 - seven56 H X t b| ≤ (constant+1)*size H 8 := by
  have he : ∀ᶠ H in atTop, PrimeSW H := exclude p
  filter_upwards [he,room53,w_table ls p w b] with H sw a hw
  intro X hx hX t ht
  have hl : size H 186 ≤ size H 8 := by
    unfold size
    exact div_le_div_of_nonneg_left (by positivity) (pow_pos a.pos _)
      (pow_le_pow_right₀ a.oneL (by decide))
  rw [add_mul,one_mul]
  exact (abs_sub_le _ (raw7 H X t b) _).trans (add_le_add
    ((separate ht X b).trans (hw X hx hX t ht)) ((remaining_gap sw a ht X b).trans hl))

def charge56 (H X : ℕ) (b : ℝ) (t : ℕ) :=
  ∑ j ∈ range 7, if j=3 then seven56 H X t b else cost (fixed H) X t (moduli H X b) (4+j)
def price56 (H X : ℕ) (b : ℝ) :=
  (insert 0 ((Icc (H/3) (H/2)).image (charge56 H X b))).max' (insert_nonempty ..)

theorem price_difference (ls : LS) (p : PrimeIntervals) (w : Weil42) (b : ℝ) :
    ∀ᶠ H : ℕ in atTop, ∀ X, H ≤ X → X < 2*H → |price55 H X b - price56 H X b| ≤ (constant+1)*size H 8 := by
  filter_upwards [debit ls p w b,room53] with H h a
  intro X hx hX
  have hc := constant_pos
  have hl := a.pos
  apply prefix_diff _ (charge55 H X b) (charge56 H X b) (by unfold size; positivity)
  intro t ht
  unfold charge55 last7 charge56
  rw [←sum_sub_distrib,sum_eq_single_of_mem 3 (by decide : 3 ∈ range 7)]
  · rw [if_pos rfl]
    exact h X hx hX t (mem_Icc.mp ht).2
  intro j _ hj
  rw [if_neg hj,sub_self]


end MX56
