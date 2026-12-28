import Multi50
import Diagonal50
import Split50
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


theorem Joint.nonzero_le (a : Joint H i X R j v r) (hd : 4 ≤ (Qs d).n)
    (x : ℤ × ℤ) :
    ‖∑ k ∈ ks H i r, ((K H i).val k:ℂ)*a.other d x k‖ ≤ 5000*(Qs d).n*(K H i).n := by
  apply (norm_sum_le _ _).trans
  apply le_trans (b:=∑ k ∈ ks H i r, (500*(Qs d).n + ‖item H i X d j v r x k‖))
  · apply sum_le_sum
    intro k hk
    let w := ((K H i).val k:ℂ)
    let p := physical H i X d j v r x k
    let c := dual23 p (k*j) v a.inverse.choose (sign X j v x)
    have hs : Summable c := (dual_cut p (g:=k*j) (v:=v) (a.lane hk).hb
      (a.lane hk).hv a.inverse.choose (sign X j v x) (by norm_num : (0:ℝ)<(1:ℕ))
      0 (frequencies 1) (freq_out 1)).1
    have eq : w * a.other d x k = w * (∑' l : ℤ, c l) - item H i X d j v r x k := by
      rw [hs.tsum_eq_add_tsum_ite 0,mul_add,add_sub_right_comm]
      have h : w * c 0 = item H i X d j v r x k := by
        unfold c
        rw [dual_at_zero]
        rfl
      rw [h,sub_self,zero_add]
      rfl
    rw [eq]
    apply (norm_sub_le _ _).trans
    apply add_le_add _ le_rfl
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (shape_le _ _)).trans
      (all_physical hd (k:=k) (j:=j) (v:=v) (a.lane hk).hb (a.lane hk).hv x _ _)
  have hc : ((ks H i r).card:ℝ) ≤ 5*(K H i).n := by
    have hl := card_filter_le (K H i).span (fun k => k.Coprime r.natAbs)
    exact_mod_cast hl.trans (span_card (K H i))
  have hp : 0 < j*v := Nat.mul_pos (lt_trans Nat.zero_lt_one a.a.big) (lt_trans Nat.zero_lt_one a.b.big)
  rw [sum_add_distrib,sum_const,nsmul_eq_mul]
  linarith [col_same (H:=H) (i:=i) (X:=X) (r:=r) x hd hp,
    mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (α:=ℝ) (Qs d).n)]

theorem diag_rest (a : Joint H i X (radius H i d D) j j r) (hd : 4 ≤ (Qs d).n)
    (hw : 0 < W) (κ : Key) (hq : ∀ q ∈ Q, 1 < q)
    (n : ℕ → ℕ → ℕ) (m : ℕ) (b : ℝ) :
    |rest H i hw X κ hq d D (firstCut H i d) n m b r j j| ≤ unitCost H i d * (K H i).n := by
  have hp : ¬ Pair H i X (radius H i d D) (firstCut H i d) j j r := fun h => h.diff rfl
  rw [shared hp a hd,abs_mul,abs_of_nonneg (fpos ..)]
  apply (mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans
    ((norm_sum_le _ _).trans (sum_le_sum (fun x _ => a.nonzero_le hd x)))) (fpos ..)).trans
  rw [sum_const,nsmul_eq_mul,plane,card_product,Tile.card_freq]
  unfold unitCost
  push_cast
  exact le_of_eq (by ring)

end MX50
