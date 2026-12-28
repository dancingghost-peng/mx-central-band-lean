import Same50
import Count50
open Finset Filter
noncomputable section
namespace MX50
open MX MX18 MX19 MX19.Estimate MX48 MX49
open scoped FourierTransform ContDiff Classical
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 18000
open Real
variable {H W X i d R : ℕ} {hw : 0 < W} {κ : Key} {Q : Finset ℕ} {hq : ∀ q ∈ Q, 1 < q}

variable {j v U D : ℕ} {r : ℤ}


/-- false removes exactly the second zero, true removes the remaining diagonal as well. -/
def takeFee (diag : Bool) (H i : ℕ) (hw : 0 < W) (X : ℕ) (κ : Key) (hq : ∀ q ∈ Q, 1 < q)
    (d D m : ℕ) (b : ℝ) (r : ℤ) (j v : ℕ) :=
  if diag = true ∧ j = v then
    ledger H i hw X κ hq d D (firstCut H i d) (nextCut H i d) m b r j v
  else debitZ H i X d (radius H i d D) (firstCut H i d) r j v
def keep (diag : Bool) (H i : ℕ) (hw : 0 < W) (X : ℕ) (κ : Key) (hq : ∀ q ∈ Q, 1 < q)
    (d D m : ℕ) (b : ℝ) (r : ℤ) (j v : ℕ) :=
  ledger H i hw X κ hq d D (firstCut H i d) (nextCut H i d) m b r j v -
    takeFee diag H i hw X κ hq d D m b r j v
theorem keep_eq (diag : Bool) (m : ℕ) (b : ℝ) :
    keep diag H i hw X κ hq d D m b r j v = if diag = true ∧ j = v then 0 else
      rest H i hw X κ hq d D (firstCut H i d) (nextCut H i d) m b r j v := by
  unfold keep takeFee rest
  split <;> simp

theorem take_le (f : Frame H i d) (hs : Divs H) (hx : H ≤ X) (hX : X < 2*H)
    (hr : r ∈ (records (cover H i hw X κ hq d) (radius H i d D)).image Rec.r)
    (hj : j ∈ shortAxis (cell H i hw X κ)) (hv : v ∈ shortAxis (cell H i hw X κ))
    (diag : Bool) (m : ℕ) (b : ℝ) :
    |takeFee diag H i hw X κ hq d D m b r j v| ≤
      unitCost H i d * (T H + if j = v then 2*((K H i).n:ℝ) else 0) := by
  have h := one_pair f hs hx hX (axis hj) (axis hv) (radius H i d D) r
  have hu := upos H i d
  unfold takeFee
  split
  · rename_i he
    obtain ⟨_,rfl⟩ := he
    have hh := rs_info f.location.2.1 hr
    have a : Joint H i X (radius H i d D) j j r :=
      ⟨axis hj,axis hj,by simp,hh.1,hh.2⟩
    have ha := diag_rest a f.location.1 hw κ hq (nextCut H i d) m b
    unfold rest at ha
    rw [if_pos rfl] at h ⊢
    rw [abs_le] at ha h ⊢
    constructor <;> linarith
  · apply h.trans
    apply mul_le_mul_of_nonneg_left _ hu
    split <;> linarith [Nat.cast_nonneg (α:=ℝ) (K H i).n]

end MX50
