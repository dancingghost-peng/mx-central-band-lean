import Finish52
open Finset Filter
noncomputable section
namespace MX53
open MX MX18 MX19 MX19.Estimate MX48 MX49
open scoped FourierTransform ContDiff Classical
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 18000
open Real MX50 MX52A

def tau (n : ℕ) := (n.divisors.card:ℝ)
theorem tn (n : ℕ) : 0 ≤ tau n := Nat.cast_nonneg _
theorem submult {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    tau (a*b) ≤ tau a * tau b := by
  have hs : (a*b).divisors ⊆ (a.divisors ×ˢ b.divisors).image times := by
    intro n hn
    obtain ⟨x,y,hx,hy,rfl⟩ := dvd_mul.mp (Nat.dvd_of_mem_divisors hn)
    exact mem_image.mpr ⟨(x,y),mem_product.mpr
      ⟨Nat.mem_divisors.mpr ⟨hx,ha.ne'⟩,Nat.mem_divisors.mpr ⟨hy,hb.ne'⟩⟩,rfl⟩
  have he := (card_le_card hs).trans card_image_le
  rw [card_product] at he
  unfold tau
  exact_mod_cast he

theorem fiber (s : Finset Two) (n : ℕ) (hn : n ∈ s.image times) (h : ∀ x ∈ s, 0 < times x) :
    ((s.filter (fun x => times x = n)).card:ℝ) ≤ tau n := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hn
  exact Nat.cast_le.mpr ((MX50.pairs s _).resolve_right (h x hx).ne')

theorem moment_step (Y : ℕ) (f g : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n) (hg : ∀ n, 0 ≤ g n)
    (hp : ∀ a b : ℕ, 0 < a → 0 < b → g (a*b) ≤ f a*f b) :
    ∑ n ∈ Icc 1 Y, tau n*g n/(n:ℝ) ≤ (∑ a ∈ Icc 1 Y, f a/(a:ℝ))^2 := by
  let A := Icc 1 Y
  let S := A ×ˢ A
  let w (x : Two) := f x.1/x.1*(f x.2/x.2)
  have hw (x : Two) : 0 ≤ w x := mul_nonneg (div_nonneg (hf _) (by positivity)) (div_nonneg (hf _) (by positivity))
  have he : (∑ a ∈ Icc 1 Y, f a/(a:ℝ))^2 = ∑ x ∈ S, w x := by
    unfold S
    rw [sq,sum_mul_sum,sum_product]
  rw [he,←sum_fiberwise_of_maps_to (s:=S) (t:=S.image times) (g:=times)
    (fun x hx => mem_image_of_mem _ hx) w]
  have hsub : A ⊆ S.image times := by
    intro n hn
    exact mem_image.mpr ⟨(1,n),mem_product.mpr ⟨mem_Icc.mpr ⟨le_rfl,
      (mem_Icc.mp hn).1.trans (mem_Icc.mp hn).2⟩,hn⟩,one_mul n⟩
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sum_nonneg (fun x _ => hw x)))
  apply sum_le_sum
  intro n hn
  let F := S.filter (fun x => times x = n)
  have hm : n.divisors ⊆ F.image Prod.fst := by
    intro a ha
    obtain ⟨⟨b,rfl⟩,h⟩ := Nat.mem_divisors.mp ha
    have h₁ : 0 < a := Nat.pos_of_ne_zero (left_ne_zero_of_mul h)
    have h₂ : 0 < b := Nat.pos_of_ne_zero (right_ne_zero_of_mul h)
    have hu := (mem_Icc.mp hn).2
    exact mem_image.mpr ⟨(a,b),mem_filter.mpr ⟨mem_product.mpr
      ⟨mem_Icc.mpr ⟨h₁,(Nat.le_mul_of_pos_right _ h₂).trans hu⟩,
       mem_Icc.mpr ⟨h₂,(Nat.le_mul_of_pos_left _ h₁).trans hu⟩⟩,rfl⟩,rfl⟩
  rw [mul_div_assoc]
  apply le_trans (b:=∑ _x ∈ F, g n/(n:ℝ))
  · rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ((card_le_card hm).trans card_image_le))
      (div_nonneg (hg n) (by positivity))
  apply sum_le_sum
  intro x hx
  obtain ⟨ha,hb⟩ := mem_product.mp (mem_filter.mp hx).1
  rw [← (mem_filter.mp hx).2]
  unfold w times
  rw [div_mul_div_comm,Nat.cast_mul]
  exact div_le_div_of_nonneg_right (hp _ _ (mem_Icc.mp ha).1 (mem_Icc.mp hb).1) (by positivity)
end MX53
