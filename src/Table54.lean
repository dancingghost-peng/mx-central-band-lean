import Combined54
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

variable {Q : Finset ℕ}
def amount54 (H i : ℕ) (hw : 0 < W) (X : ℕ) (_hq : ∀ q ∈ Q, 1 < q) (d t : ℕ) :=
  let l := lab H i
  let g := (l.grid hw).prune X
  let inner := ∑ k ∈ g.good (Labels.lower H) t,
    ((band Q d).card:ℝ)*beta2 (g.cell k)*(0:ℝ)/16
  Real.sqrt ((l.I.card:ℝ)*(2*W)^4 * inner) + g.endpoint (band Q d) X t +
    boundaryCharge ((l.grid hw).removed X (Labels.lower H) t) (band Q d) X

def charges54 (H : ℕ) (hw : 0 < W) (X : ℕ) (hq : ∀ q ∈ Q, 1 < q) (t : ℕ) :=
  max (debit (table H hw) X t Q)
    (∑ i ∈ indices H, ∑ d ∈ bands Q, amount54 H i hw X hq d t)
def sums54 (H : ℕ) (hw : 0 < W) (X : ℕ) (hq : ∀ q ∈ Q, 1 < q) :=
  insert 0 ((Icc (H/3) (H/2)).image (charges54 H hw X hq))
def price54 (H : ℕ) (hw : 0 < W) (X : ℕ) (hq : ∀ q ∈ Q, 1 < q) :=
  (sums54 H hw X hq).max' (insert_nonempty ..)
theorem amount_eq (hw : 0 < W) (hq : ∀ q ∈ Q, 1 < q) (t : ℕ) :
    amount54 H i hw X hq d t =
      (((lab H i).grid hw).prune X).endpoint (band Q d) X t +
      boundaryCharge (((lab H i).grid hw).removed X (Labels.lower H) t) (band Q d) X := by
  simp [amount54]

theorem outer54 (ls : LS) (sw : PrimeSW H) (c : Context H i d X) (hw : 0 < width H)
    (hq : ∀ q ∈ Q, 1 < q) (t : ℕ) :
    |amount53 H i hw X hq d t - amount54 H i hw X hq d t| ≤ (H:ℝ)/(logScale H)^30 := by
  obtain ⟨f⟩ := c.geom
  have a := c.ok
  have hl := a.pos
  apply le_trans (b:=globalCap H i d)
  · unfold amount53 amount54 globalCap
    dsimp only
    rw [add_sub_add_right_eq_sub,add_sub_add_right_eq_sub]
    apply roots
    apply gdiff (by positivity) (by positivity) (by unfold nearCap MX50.rate; positivity)
    · change (({i} : Finset ℕ).card:ℝ)*(2*width H)^4 ≤ _
      rw [card_singleton,Nat.cast_one,one_mul]
      exact fine a
    · exact (fine_count a hw X i t).2
    · intro k _
      refine ⟨by unfold beta2;positivity,?_⟩
      apply mul_le_mul (q_count Q d) _ (by unfold beta2;positivity) (by positivity)
      apply (MX53.beta f hw X k).trans
      rw [mul_comm 5, mul_assoc]
      exact mul_le_mul_of_nonneg_left a.mul (Nat.cast_nonneg _)
    · intro k _
      rw [sub_zero,abs_of_nonneg (by unfold bill53;positivity)]
      exact pair_bill ls sw c hw k hq
  exact MX53.algebra a.oneL (Nat.cast_nonneg _) (by exact_mod_cast (Qs d).pos)
    (by exact_mod_cast MX53.volume f) (by linarith [a.large])

end MX54
