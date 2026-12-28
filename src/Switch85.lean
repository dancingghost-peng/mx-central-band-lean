import Power85
open Finset Filter
noncomputable section
namespace MX85
open MX MX18 MX19 MX19.Estimate MX48 MX49 MX50
open scoped FourierTransform ContDiff Classical
set_option autoImplicit false
set_option maxHeartbeats 7000000
set_option maxRecDepth 22000
open Real

open MXB72 (TinyDiv Uniform extra each offBound nonneg deltaH)
open MX19.Estimate.Spec
variable {H W X i d R : ℕ} {hw : 0 < W} {κ : Key} {Q : Finset ℕ} {hq : ∀ q ∈ Q, 1 < q}
variable {j v U D : ℕ} {r : ℤ}

/-- The projected supports are independent of the code used for the smooth scales. -/
structure Valid (H i X d R : ℕ) (S : Finset ℕ) (G : Finset ℤ) : Prop where
  ax : ∀ j ∈ S, Axes H i X j
  far : ∀ r ∈ G, ((R:ℤ)<r ∨ r < -(R:ℤ)) ∧ r.natAbs*(Qs d).n ≤ 8*(N H i).n

variable {S : Finset ℕ} {G : Finset ℤ}

namespace Valid
variable (s : Valid H i X d R S G)
include s
theorem jcount : (S.card:ℝ) ≤ 2*J H i := by
  have he : S ⊆ range (2*J H i) := fun _ hj => mem_range.mpr (s.ax _ hj).span.2.2
  exact_mod_cast (card_le_card he).trans_eq (card_range _)
theorem rcount : (G.card:ℝ) ≤ 16*MX50.rate H i d := by
  let m := ⌊8 * MX50.rate H i d⌋₊
  have hb : G ⊆ (frequencies m).erase 0 := by
    intro r hr
    obtain ⟨hf,hb⟩ := s.far _ hr
    have hm : r.natAbs ≤ m := by
      apply Nat.le_floor
      rw [MX50.rate,← mul_div_assoc,le_div_iff₀ (by exact_mod_cast (Qs d).pos : (0:ℝ)<(Qs d).n)]
      exact_mod_cast hb
    exact mem_erase.mpr ⟨by omega,mem_Icc.mpr (by omega)⟩
  have he := card_le_card hb
  rw [Tile.card_freq] at he
  have hl : (m:ℝ) ≤ 8*MX50.rate H i d := Nat.floor_le (mul_nonneg (by norm_num) (MX50.rpos ..))
  linarith [show (G.card:ℝ) ≤ 2*m by exact_mod_cast he]
theorem joint (f : Frame H i d) (hr : r ∈ G) (hj : j ∈ S) (hv : v ∈ S) (he : r ∣ (j:ℤ)-v) :
    Joint H i X R j v r :=
  ⟨s.ax _ hj,s.ax _ hv,he,(s.far _ hr).1,Nat.le_of_mul_le_mul_right
    ((s.far _ hr).2.trans f.location.2.1) (Qs d).pos⟩
end Valid

variable (s : Valid H i X d (radius H i d D) S G)
include s
theorem take_le (f : Frame H i d) (hs : Divs H) (hx : H ≤ X) (hX : X < 2*H)
    (hr : r ∈ G)
    (hj : j ∈ S) (hv : v ∈ S)
    (diag : Bool) (m : ℕ) (b : ℝ) :
    |takeFee diag H i hw X κ hq d D m b r j v| ≤
      unitCost H i d * (T H + if j = v then 2*((K H i).n:ℝ) else 0) := by
  have h := one_pair f hs hx hX (s.ax _ hj) (s.ax _ hv) (radius H i d D) r
  have hu := upos H i d
  unfold takeFee
  split
  · rename_i he
    obtain ⟨_,rfl⟩ := he
    have a : Joint H i X (radius H i d D) j j r :=
      s.joint f hr hj hj (by simp)
    have ha := diag_rest a f.location.1 hw κ hq (nextCut H i d) m b
    unfold MX50.rest at ha
    rw [if_pos rfl] at h ⊢
    rw [abs_le] at ha h ⊢
    constructor <;> linarith
  · apply h.trans
    apply mul_le_mul_of_nonneg_left _ hu
    split <;> linarith [Nat.cast_nonneg (α:=ℝ) (K H i).n]
theorem paid_le (w : Weil42) (f : Frame H i d) (hs : TinyDiv H) (hu : Uniform H)
    (hX : X < 2*H)
    (hr : r ∈ G)
    (hj : j ∈ S) (hv : v ∈ S) :
    (paid (cover H i hw X κ hq d) (radius H i d D) (firstCut H i d) r j v).re ≤
      takeFee true H i hw X κ hq d D 0 0 r j v + extra H i d r j v := by
  by_cases e : j = v
  · subst v
    have hn : ¬Pair H i X (radius H i d D) (firstCut H i d) j j r := fun h => h.diff rfl
    simp only [extra,ne_eq,not_true_eq_false,false_and,if_false,takeFee,and_self,if_true,
      ledger,dif_neg hn,add_zero,le_refl]
  have he : takeFee true H i hw X κ hq d D 0 0 r j v =
      debitZ H i X d (radius H i d D) (firstCut H i d) r j v := if_neg (fun h => e h.2)
  rw [he]
  by_cases hr' : r ∣ (j:ℤ)-v
  · have hsz := (s.far _ hr).2
    let a := s.joint f hr hj hv hr'
    rw [a.nonzero f.location.1 hw κ hq,Complex.re_ofReal_mul,Complex.add_re,mul_add,
      extra,if_pos ⟨e,hr'⟩]
    apply add_le_add _ ((le_abs_self _).trans (other_all w f hs hu a hX hsz))
    unfold debitZ
    split
    · apply mul_le_mul_of_nonneg_left _ (fpos ..)
      let g := line H i X d j v r
      change (∑ x ∈ plane (firstCut H i d), g x).re ≤ _
      rw [←sum_fiberwise_of_maps_to (fun x h => mem_image_of_mem (label j v) h) g,Complex.re_sum]
      exact sum_le_sum fun _ _ => Complex.re_le_norm _
    exact le_rfl
  have hn : ¬Pair H i X (radius H i d D) (firstCut H i d) j v r := fun h => hr' h.div
  simp [paid,e,hr',debitZ,hn,extra]


theorem zero_sum (f : Frame H i d) (hs : Divs H) (hx : H ≤ X) (hX : X < 2*H)
    (hw : 0 < W) (κ : Key) (hq : ∀ q ∈ Q, 1 < q) :
    2*(∑ r∈G, ∑ j∈S, ∑ v∈S, takeFee true H i hw X κ hq d D 0 0 r j v) ≤ zBound H i d := by
  have step (r : ℤ) (hr : r ∈ G) (j : ℕ) (hj : j ∈ S) :
      ∑ v ∈ S, takeFee true H i hw X κ hq d D 0 0 r j v ≤
        unitCost H i d * (3*(T H)^2*(K H i).n) := by
    have ht := t_one f
    apply (sum_le_sum fun v hv => (le_abs_self _).trans (take_le s f hs hx hX hr hj hv true 0 0)).trans
    rw [←mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,sum_ite_eq,if_pos hj]
    exact mul_le_mul_of_nonneg_left ((add_le_add (mul_le_mul_of_nonneg_right s.jcount
      (by linarith : 0 ≤ T H)) le_rfl).trans (absorb f)) (upos ..)
  apply (mul_le_mul_of_nonneg_left (sum_le_sum fun r hr =>
    sum_le_sum (step r hr)) (by norm_num : (0:ℝ) ≤ 2)).trans
  simp only [sum_const,nsmul_eq_mul]
  have h := upos H i d
  rw [zBound,mul_assoc (2:ℝ) _ (2*J H i:ℝ),mul_assoc (2:ℝ),mul_assoc (16*MX50.rate H i d)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul s.rcount
    (mul_le_mul_of_nonneg_right s.jcount (by positivity)) (by positivity)
    (mul_nonneg (by norm_num) (MX50.rpos ..))) (by norm_num)

theorem off_sum (f : Frame H i d) (hs : TinyDiv H) :
    2*(∑ r ∈ G, ∑ j ∈ S, ∑ v ∈ S, extra H i d r j v) ≤ offBound H i d := by
  have he := nonneg H i d
  have ht : 0 ≤ deltaH H := by unfold deltaH;positivity
  have hj : (S.card:ℝ) ≤ 2*J H i := s.jcount
  have one (j : ℕ) (h₁ : j ∈ S) (v : ℕ) (h₂ : v ∈ S) :
      ∑ r ∈ G, extra H i d r j v ≤ 2*deltaH H * each H i d := by
    by_cases e : j = v
    · simp only [extra,e,ne_eq,not_true_eq_false,false_and,if_false,sum_const_zero]
      positivity
    simp only [extra,e,ne_eq,not_false_eq_true,true_and,←sum_filter,sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (r_shared f hs (s.ax _ h₁) (s.ax _ h₂) e G) he
  unfold offBound
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [sum_comm]
  apply le_trans (b:=∑ _ ∈ S, (2*(J H i:ℝ))*(2*deltaH H*each H i d))
  · apply sum_le_sum
    intro j h₁
    rw [sum_comm]
    apply (sum_le_sum (one j h₁)).trans
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hj (by positivity)
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hj (by positivity)


theorem joint_bound (w : Weil42) (f : Frame H i d) (hs : TinyDiv H) (ht : Divs H)
    (hu : Uniform H) (hx : H ≤ X) (hX : X < 2*H)
    (hw : 0 < W) (κ : Key) (hq : ∀ q ∈ Q, 1 < q) :
    2*(∑ r ∈ G, ∑ j ∈ S, ∑ v ∈ S, paid (cover H i hw X κ hq d)
      (radius H i d D) (firstCut H i d) r j v).re ≤ zBound H i d + offBound H i d := by
  simp only [Complex.re_sum]
  apply (mul_le_mul_of_nonneg_left (sum_le_sum fun r hr =>
    sum_le_sum fun j hj => sum_le_sum fun v hv => paid_le s w f hs hu hX hr hj hv)
    (by norm_num : (0:ℝ) ≤ 2)).trans
  simp only [sum_add_distrib, mul_add]
  exact add_le_add (zero_sum s f ht hx hX hw κ hq) (off_sum s f hs)

end MX85
