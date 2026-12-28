import Period51
open Finset Filter
noncomputable section
namespace MX51
open MX MX18 MX19 MX19.Estimate MX48 MX49
open scoped FourierTransform ContDiff Classical
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 18000
open Real MX19.Estimate.Spec MX50
variable {H W X i d R : ℕ} {hw : 0 < W} {κ : Key} {Q : Finset ℕ} {hq : ∀ q ∈ Q, 1 < q}

variable {j v U D : ℕ} {r : ℤ}


def each (H i d : ℕ) : ℝ := MX50.factor H i d * ((2*(firstCut H i d:ℝ))^2 *
    (5*(K H i).n*per H i))
theorem nonneg (H i d : ℕ) : 0 ≤ each H i d := by
  have := per_pos H i
  unfold each MX50.factor
  positivity

theorem one_side (w : Weil42) (f : Frame H i d) (hs : Divs H) (hu : Uniform H)
    (a : Joint H i X (radius H i d D) j v r) (hX : X < 2*H)
    (hr : r.natAbs*(Qs d).n ≤ 8*(N H i).n) (hc : ¬ j.Coprime v)
    (hw : 0 < W) (κ : Key) (hq : ∀ q ∈ Q, 1 < q) (m : ℕ) (b : ℝ) :
    |rest H i hw X κ hq d D (firstCut H i d) (nextCut H i d) m b r j v| ≤ each H i d := by
  have hp : ¬ Pair H i X (radius H i d D) (firstCut H i d) j v r := fun h => hc h.cop
  have hk : ((ks H i r).card:ℝ) ≤ 5*(K H i).n := by
    have hl := card_filter_le (K H i).span (fun k => k.Coprime r.natAbs)
    exact_mod_cast hl.trans (span_card (K H i))
  rw [shared hp a f.location.1,abs_mul,abs_of_nonneg (fpos ..)]
  unfold each
  apply mul_le_mul_of_nonneg_left _ (fpos ..)
  apply (Complex.abs_re_le_norm _).trans
  apply (norm_sum_le _ _).trans
  apply le_trans (b:=∑ _x ∈ plane (firstCut H i d), 5*(K H i).n*per H i)
  · apply sum_le_sum
    intro x hx
    apply (norm_sum_le _ _).trans
    apply le_trans (b:=∑ _k ∈ ks H i r, per H i)
    · apply sum_le_sum
      intro k hm
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (shape_le _ _)).trans
        (period w f hs hu a hX hr hm hx)
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hk (per_pos ..)
  rw [sum_const,nsmul_eq_mul,plane,card_product,Tile.card_freq]
  push_cast
  exact le_of_eq (by ring)

def regularOnly (H i X d D m : ℕ) (b : ℝ) (r : ℤ) (j v : ℕ) :=
  let U := firstCut H i d
  let n := nextCut H i d j v
  if hp : Pair H i X (radius H i d D) U j v r then
    ∑ e ∈ tags U j v, if he : e ∈ tags U j v then
      MX50.factor H i d * (((Tile.mk hp he).track d).remainder n m +
      ((n:ℝ)+1)*(24*(Qs d).n*(H:ℝ)^(b-1/125))) else 0
  else 0

def changeRow (H i : ℕ) (hw : 0 < W) (X : ℕ) (κ : Key) (hq : ∀ q ∈ Q, 1 < q)
    (d D m : ℕ) (b : ℝ) (r : ℤ) (j v : ℕ) :=
  keep true H i hw X κ hq d D m b r j v - regularOnly H i X d D m b r j v

end MX51
