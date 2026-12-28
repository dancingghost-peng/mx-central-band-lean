import Data57
import Tail57
import Off57
open Finset Filter
noncomputable section
namespace MX57
open MX MX18 MX19 MX19.Estimate MX48 MX49 MX50
open scoped FourierTransform ContDiff Classical
set_option autoImplicit false
set_option maxHeartbeats 11000000
set_option maxRecDepth 22000
open Real

open MX19.Estimate.Spec
variable {H W X i d R : ℕ} {hw : 0 < W} {κ : Key} {Q : Finset ℕ} {hq : ∀ q ∈ Q, 1 < q}
variable {j v U D : ℕ} {r : ℤ}

open MX52A

/-- Entire short intervals in the selected boxes lie below the square of the roughness cut. -/
theorem short_prime (f : Frame H i d) (a : Axes H i X j) : j.Prime := by
  have hh := f.h
  have hh' := zero_lt_one.trans hh
  have hj : 0 < j := lt_trans Nat.zero_lt_one a.big
  have ha : (j:ℝ) ≤ 2*J H i := by exact_mod_cast a.span.2.2.le
  have ht := logb_le_logb_of_le hh (by positivity) ha
  have hJ := f.jp
  rw [logb_mul (by norm_num) (by positivity)] at ht
  have hlow : (j:ℝ) < (MX48.cut H)^2 := by
    rw [MX48.cut,←rpow_mul_natCast hh'.le,←logb_lt_iff_lt_rpow hh (by positivity)]
    have := f.tiny
    have := f.Jh
    have := (lengths f.box).1
    push_cast
    unfold ε at *
    linarith
  by_contra h
  have h₂ := a.rough j.minFac (Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime (by have := a.big;omega),
    Nat.minFac_dvd _,hj.ne'⟩)
  have h₃ := hlow.trans_le (pow_le_pow_left₀ (by unfold MX48.cut;positivity) h₂.le 2)
  exact (not_lt_of_ge (Nat.minFac_sq_le_self hj h)) (by exact_mod_cast h₃)

theorem shell_cost (f : Frame H i d) (hi : Good H i) (hu : LogRoom H) (sp : SpecSide f.z f.b)
    (hx : H ≤ X) (hX : X < 2*H)
    (hr : r.natAbs*(Qs d).n ≤ 8*(N H i).n) (D j v : ℕ)
    (he : MX52.specOnly H i X d D f.b r j v ≠ 0) :
    j ≠ v ∧ r ∣ (j:ℤ)-v ∧
    |MX52.specOnly H i X d D f.b r j v| ≤ specRow H i d := by
  unfold MX52.specOnly at *
  dsimp only at he ⊢
  split at he
  · rename_i a
    refine ⟨a.diff,a.div,?_⟩
    rw [if_pos a,sum_const,nsmul_eq_mul,abs_of_nonneg (by unfold MX50.factor;positivity)]
    have l := f.full hi sp hx hX a hr
    have ht : (Nat.log 2 X:ℝ)+1 ≤ T H :=
      le_trans (add_le_add_left (Nat.cast_le.mpr (Nat.log_mono_right hX.le)) _) hu
    have hn : (nextCut H i d j v:ℝ)+1 ≤ T H :=
      le_trans (by gcongr; exact (cut_pair a l).2.2) ht
    have ha : ((tags (firstCut H i d) j v).card:ℝ) ≤ 2*T H := by
      have hh := Nat.cast_le (α:=ℝ) |>.mpr (tags_bound a l)
      push_cast at hh
      exact hh.trans (by gcongr)
    unfold specRow
    have hp := fpos H i d
    have ht' : 0 ≤ T H := by unfold T;positivity
    have hs : (H:ℝ)^(f.b-1/125) ≤ (K H i).n*(H:ℝ)^(-(1/126:ℝ)) := by
      have hh := f.h
      have hk := (K H i).pos
      have hp := zero_lt_one.trans hh
      rw [←logb_le_logb hh (by positivity) (by positivity),logb_mul (by positivity) (by positivity),
        logb_rpow hp hh.ne',logb_rpow hp hh.ne']
      have := f.Kl
      unfold ε at *
      linarith
    gcongr ?_ * (_ * (?_ * (_ * ?_)))
  · exact (he rfl).elim

def bandFee (H i d : ℕ) := specRow H i d + MX52.each H i d
theorem band_pos (H i d : ℕ) : 0 ≤ bandFee H i d := add_nonneg (spec_nonneg ..) (MX52.nonneg ..)

def extraS (H i d : ℕ) (r : ℤ) (j v : ℕ) :=
  if j ≠ v ∧ r ∣ (j:ℤ)-v then bandFee H i d else 0

theorem paid_spec (f : Frame H i d) (hi : Good H i) (sp : SpecSide f.z f.b)
    (he : SpectralInput H D) (hl : LogRoom H) (hu : MX52.Ready H MX52.order)
    (hx : H ≤ X) (hX : X < 2*H)
    (hr : r ∈ (records (cover H i hw X κ hq d) (radius H i d D)).image Rec.r)
    (hj : j ∈ shortAxis (cell H i hw X κ)) (hv : v ∈ shortAxis (cell H i hw X κ)) :
    (paid (cover H i hw X κ hq d) (radius H i d D) (firstCut H i d) r j v).re ≤
      takeFee true H i hw X κ hq d D 0 0 r j v + extraS H i d r j v := by
  by_cases e : j = v
  · subst v
    have hn : ¬Pair H i X (radius H i d D) (firstCut H i d) j j r := fun h => h.diff rfl
    simp only [extraS,ne_eq,not_true_eq_false,false_and,if_false,takeFee,and_self,if_true,
      ledger,dif_neg hn,add_zero,le_refl]
  have hz : takeFee true H i hw X κ hq d D 0 0 r j v =
      debitZ H i X d (radius H i d D) (firstCut H i d) r j v := if_neg (fun h => e h.2)
  rw [hz]
  by_cases hr' : r ∣ (j:ℤ)-v
  · obtain ⟨y,hy,ey⟩ := mem_image.mp hr
    have hsz : r.natAbs*(Qs d).n ≤ 8*(N H i).n := ey ▸ (rec_info hy).2.1
    have hc := (Nat.coprime_primes (short_prime f (axis hj)) (short_prime f (axis hv))).mpr e
    have hp := pair_of_mem f.location.2.1 f.first_info.2.2.2.1 f.first_info.2.2.2.2 hr hj hv e hr' hc
    let p := f.full hi sp hx hX hp hsz
    apply le_trans (b:=ledger H i hw X κ hq d D (firstCut H i d) (nextCut H i d)
      MX52.order f.b r j v)
    · rw [ledger,dif_pos hp,paid_exact,Complex.re_sum]
      apply sum_le_sum
      intro l hg
      rw [dif_pos hg]
      exact (Complex.re_le_norm _).trans (he i X hw κ hq d f.location.1 ⟨hp,hg⟩ hsz p MX52.order)
    rw [extraS,if_pos ⟨e,hr'⟩,add_comm,←sub_le_iff_le_add]
    change rest H i hw X κ hq d D (firstCut H i d) (nextCut H i d) MX52.order f.b r j v ≤ _
    have hrw : rest H i hw X κ hq d D (firstCut H i d) (nextCut H i d) MX52.order f.b r j v =
        MX51.regularOnly H i X d D MX52.order f.b r j v := by
      rw [MX50.regular hp]
      unfold MX51.regularOnly
      simp only [dif_pos hp]
    rw [hrw]
    have ht := (abs_le.mp (on_row f hi sp hu hx hX hsz D j v f.b)).2
    have hb : MX52.specOnly H i X d D f.b r j v ≤ specRow H i d := by
      by_cases h : MX52.specOnly H i X d D f.b r j v = 0
      · rw [h]; exact spec_nonneg ..
      exact le_of_abs_le (shell_cost f hi hl sp hx hX hsz D j v h).2.2
    unfold bandFee
    linarith only [ht,hb]
  have hn : ¬Pair H i X (radius H i d D) (firstCut H i d) j v r := fun h => hr' h.div
  simp [paid,e,hr',debitZ,hn,extraS]

def offSpec (H i d : ℕ) := 2*((2*(J H i:ℝ))*((2*(J H i:ℝ))*(2*deltaH H*bandFee H i d)))

theorem extraS_le (f : Frame H i d) (hs : TinyDiv H) (X : ℕ) (κ : Key) (hw : 0 < W)
    (G : Finset ℤ) :
    let S := shortAxis (cell H i hw X κ)
    2*(∑ r ∈ G, ∑ j ∈ S, ∑ v ∈ S, extraS H i d r j v) ≤ offSpec H i d := by
  intro S
  have he := band_pos H i d
  have ht : 0 ≤ deltaH H := by unfold deltaH;positivity
  have hj : (S.card:ℝ) ≤ 2*J H i := j_count ..
  have one (j : ℕ) (h₁ : j ∈ S) (v : ℕ) (h₂ : v ∈ S) :
      ∑ r ∈ G, extraS H i d r j v ≤ 2*deltaH H * bandFee H i d := by
    by_cases e : j = v
    · simp only [extraS,e,ne_eq,not_true_eq_false,false_and,if_false,sum_const_zero]
      positivity
    simp only [extraS,e,ne_eq,not_false_eq_true,true_and,←sum_filter,sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (r_shared f hs (axis h₁) (axis h₂) e G) he
  unfold offSpec
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [sum_comm]
  apply le_trans (b:=∑ _ ∈ S, (2*(J H i:ℝ))*(2*deltaH H*bandFee H i d))
  · apply sum_le_sum
    intro j h₁
    rw [sum_comm]
    apply (sum_le_sum (one j h₁)).trans
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hj (by positivity)
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hj (by positivity)

end MX57
