import Root50
import Grid50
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


theorem gdiff {ι : Type} {S : Finset ι} {g h a : ι → ℝ} {B C D E : ℝ}
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hE : 0 ≤ E) (hb : B ≤ D) (hd : (S.card:ℝ) ≤ D)
    (ha : ∀ k ∈ S, 0 ≤ a k ∧ a k ≤ C) (hh : ∀ k ∈ S, |g k-h k| ≤ E) :
    |B * (∑ k ∈ S, a k*g k/16) -
    B * (∑ k ∈ S, a k*h k/16)| ≤ D*(D*C*E) := by
  have hl := discretize (g:=g) (h:=h) hB hC hE hb hd ha (fun k hk => by linarith [(abs_le.mp (hh k hk)).2])
  have hr := discretize (g:=h) (h:=g) hB hC hE hb hd ha (fun k hk => by linarith [(abs_le.mp (hh k hk)).1])
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem difference (diag : Bool) (f : Frame H i d) (hs : Divs H) (hx : H ≤ X) (hX : X < 2*H)
    (hw : 0 < W) (hw' : (W:ℝ) ≤ T H) (hq : ∀ q ∈ Q, 1 < q) (D m₁ m₂ t : ℕ) :
    |MX49.amount H i hw X hq d D m₁ m₂ t - amountR diag H i hw X hq d D m₁ m₂ t| ≤
    (H:ℝ)^(997/1000:ℝ) := by
  apply le_trans _ (outer_le f)
  unfold MX49.amount amountR outerBound
  dsimp only
  rw [add_sub_add_right_eq_sub, add_sub_add_right_eq_sub,mul_assoc ((2*T H)^4) (2*(Qs d).n:ℝ)]
  apply roots
  apply gdiff (by positivity) (by unfold T; positivity) (sqrt_nonneg _)
  · change (({i} : Finset ℕ).card:ℝ)*(2*W)^4 ≤ _
    rw [card_singleton,Nat.cast_one,one_mul]
    gcongr
  · exact (show (((((lab H i).grid hw).prune X).good (Labels.lower H) t).card:ℝ) ≤
      (2*(W:ℝ))^4 by exact_mod_cast good_count H i hw X t).trans (by gcongr)
  · intro k _
    refine ⟨by unfold beta2; positivity,?_⟩
    exact mul_le_mul (q_count Q d) (beta_le f hs hw X k) (by unfold beta2; positivity) (by positivity)
  · exact fun k _ => inner_le diag f hs hx hX hw k hq D m₁ m₂

end MX50
