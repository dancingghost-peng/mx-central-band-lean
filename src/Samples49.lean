import Params49
import Column49
import Motion49
open Finset Filter
noncomputable section
namespace MX49
open MX MX19 MX18 MX48
open scoped Classical ContDiff
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
variable {H i X R U j v : ℕ} {r : ℤ} {e : ℤ × ℕ}
open MX19.Estimate MX19.Estimate.Spec MX19.Bands23 MX19.Track23
open Real
namespace Tile
variable (a : Tile H i X R U j v r e) {d n m : ℕ} {b : ℝ}
variable (A : Bands23) (neg : Bool)

open MeasureTheory
theorem pick_le (l : ℕ) :
    |((pick U j v e l).1:ℝ)| ≤ U ∧ |((pick U j v e l).2:ℝ)| ≤ U := by
  by_cases h : l ∈ dets U j v e
  · have ht := in_plane (mem_filter.mp (picks h).1).1
    have h₁ : (((pick U j v e l).1.natAbs):ℝ) ≤ U := by exact_mod_cast ht.2.1
    have h₂ : (((pick U j v e l).2.natAbs):ℝ) ≤ U := by exact_mod_cast ht.2.2.2
    simpa using And.intro h₁ h₂
  · simp [pick,h]

theorem bounded (p : Lengths H i X d U j v n r b)
    (hm : m ≤ n) (h : Motion H i X d n U r) (l : ℕ) (y : ℝ) (hy : (a.row A neg d n m).Active y) :
    vector X H i d j v U e r m l y ((H:ℝ)^δ) neg ∈ fixed.pars := by
  obtain ⟨⟨h₀,h₁⟩,h₂⟩ := a.active A neg y hy
  have hq : (0:ℝ) < (Qs d).n := by exact_mod_cast (Qs d).pos
  have hh := p.hh
  have hx := p.hx
  have hk := (K H i).pos
  have ht := (M H i).pos
  have hn := (N H i).pos
  have hj := a.Jpos
  have hr : 0 < |(r:ℝ)| := abs_pos.mpr (by exact_mod_cast (show r ≠ 0 by have := a.toPair.rpos; omega))
  have hh' : (2:ℝ)^m ≤ 2^n := pow_le_pow_right₀ (by norm_num) hm
  have ha : ((K H i).n:ℝ)*j ≤ 2*(N H i).n := by
    have hs := Nat.mul_le_mul_left (K H i).n a.left.span.2.2.le
    rw [mul_left_comm] at hs
    exact_mod_cast hs
  obtain ⟨hb,hu,hv⟩ := h
  have hz := pick_le (U:=U) (j:=j) (v:=v) (e:=e) l
  apply params (J:=(J H i:ℝ)) neg (by positivity) (by positivity) (by exact_mod_cast a.right.span.2.1)
    (by exact_mod_cast a.left.span.2.1) hq (by positivity) (by positivity) (by positivity)
    (by positivity) (by positivity) hr ha hb hz.1 hz.2 _ h₂ _ hu _ (hh'.trans hv)
  · rw [abs_of_pos (by linarith : 0 < y)]
    exact h₁
  · rw [mul_comm]
    apply p.first.trans
    rw [mul_comm ((Qs d).n:ℝ)]
    exact mul_le_mul_of_nonneg_right (passes hh).1 hq.le
  · have hc := a.cpos
    rw [mul_comm,← Nat.cast_mul,mul_comm ((H:ℝ)^δ)]
    exact (mul_le_mul_of_nonneg_right hh' hq.le).trans
      (p.second.trans (mul_le_mul_of_nonneg_left (passes hh).2 hc.le))

theorem sheet_support (l : ℕ) (y : ℝ) :
    tsupport (⇑((a.row A neg d n m).F y l)) ⊆
      (fun z => z+move (C H i j v) (2^m)) ⁻¹' fixed.box := by
  apply closure_minimal _ (fixed.cb.isClosed.preimage (by fun_prop))
  intro z hz
  change z+move (C H i j v) (2^m) ∈ Metric.closedBall (0 : Plane) 12
  by_contra hn
  apply hz
  change ((pad (z+move (C H i j v) (2^m)):ℂ) * _) = 0
  rw [pad.zero_of_le_dist (le_of_not_ge (mt Metric.mem_closedBall.mpr hn)),Complex.ofReal_zero,zero_mul]

def samples (hd : 4 ≤ (Qs d).n) (p : Lengths H i X d U j v n r b)
    (hm : m ≤ n) (h : Motion H i X d n U r) (hl : 5 ≤ (H:ℝ)^δ) :
    Samples H (a.row A neg d n m) fixed (Qs d).n where
  T := Set.Icc 0 (5*(Qs d).n:ℝ)
  hm := measurableSet_Icc
  hf := isCompact_Icc.measure_lt_top.ne
  hl := by
    rw [Real.volume_real_Icc,sub_zero,max_eq_left (by positivity),mul_comm]
    exact mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg _)
  hc := by
    intro y hy
    have ht := (a.active A neg y hy).1
    exact ⟨by linarith [Nat.cast_nonneg (α:=ℝ) (Qs d).n],ht.2⟩
  L := (H:ℝ)^δ
  pos := by linarith
  lim := le_rfl
  sample y hy l _ := ⟨_,a.bounded A neg p hm h l y hy,_,a.sheet_support A neg l y,
    a.column A neg hd (by linarith) l y⟩
end Tile
end MX49
