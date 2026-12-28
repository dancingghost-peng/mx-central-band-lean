import Residual72
open Finset Filter
noncomputable section
namespace MX72
open MX MX19 MX19.Estimate MX19.Estimate.Spec
open MX48 (moduli bands band oriented Perm undo preserve invert tile low cut rough)
open MX55 (active55 tileSum highTile activeTags size routeB routeT routeW sorted55 perm55)
open MX71 (fits hasSingle)
open scoped FourierTransform Classical
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
variable {H d X q n k j c t : ℕ} {e : MX48.Ax} {x : Four}

open MX53 (Room)
open Real
def buckets (H : ℕ) (B : ℝ) := ((Icc 1 H).filter (Central H B)).image (Nat.log 2)

theorem count_buckets (a : Room H) (B : ℝ) :
    ((buckets H B).card:ℝ) ≤ MX65.bill H (|B|+430) := by
  let S := buckets H B
  have h₂ : 0 < log 2 := log_pos (by norm_num)
  have edge (k : ℕ) (hk : k ∈ S) :
      logScale H / 2 - (|B|+430)*log (logScale H) - log 2 ≤ (k:ℝ)*log 2 ∧
      (k:ℝ)*log 2 ≤ logScale H / 2 + (|B|+430)*log (logScale H) := by
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hk
    obtain ⟨he,hq⟩ := mem_filter.mp hq
    have hz : 1 ≤ (q:ℝ) := by exact_mod_cast (mem_Icc.mp he).1
    have hh := abs_le.mp (show |log q-logScale H/2| ≤ _ from hq)
    rw [← natFloor_logb_natCast]
    push_cast
    have hr := Nat.floor_le (logb_nonneg (by norm_num : (1:ℝ)<2) hz)
    have hl := Nat.lt_floor_add_one (logb 2 q)
    rw [logb] at hr hl ⊢
    have h₁ := (le_div_iff₀ h₂).mp hr
    have h₃ := (div_lt_iff₀ h₂).mp hl
    constructor <;> linarith
  change (S.card:ℝ) ≤ _
  rcases S.eq_empty_or_nonempty with h|h
  · rw [h,card_empty,Nat.cast_zero];unfold MX65.bill;positivity
  have hs : S ⊆ Icc (S.min' h) (S.max' h) :=
    fun k hk => mem_Icc.mpr ⟨min'_le _ k hk,le_max' _ k hk⟩
  apply (Nat.cast_le.mpr (card_le_card hs)).trans
  have he := S.min'_le _ (S.max'_mem h)
  rw [Nat.card_Icc,Nat.cast_sub (by omega),Nat.cast_add,Nat.cast_one,MX65.bill,abs_mul,abs_of_nonneg (by positivity : 0 ≤ |B|+430),
    abs_of_nonneg (log_nonneg a.oneL)]
  rw [← sub_le_iff_le_add',le_div_iff₀ h₂]
  linarith [(edge _ (S.min'_mem h)).1,(edge _ (S.max'_mem h)).2]


end MX72
