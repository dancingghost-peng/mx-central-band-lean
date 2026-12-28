import Rough53
import Rectangle53
open Finset Filter
noncomputable section
namespace MX53
open MX MX18 MX19 MX19.Estimate MX48 MX49
open scoped FourierTransform ContDiff Classical
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 18000
open Real MX50 MX52A

variable {q y R : ℕ} {C : Finset Four}
def Adj (C : Finset Four) (q y R : ℕ) (a : Two) :=
  (hits C q y).filter (fun b => near q R a b)

theorem neighbors (hq : 0 < q) {a : Two} (ha : a ∈ hits C q y) :
    ((Adj C q y R a).image times).card ≤ 2*R+1 := by
  let S : Finset ℤ := Icc (-(R:ℤ)) R
  let move (r : ℤ) := ((times a:ℤ)+q*r).toNat
  have hs : (Adj C q y R a).image times ⊆ S.image move := by
    intro n hn
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hn
    obtain ⟨h,hl,hu⟩ := mem_filter.mp hb
    have he : times a ≡ times b [MOD q] := (mem_filter.mp ha).2.trans (mem_filter.mp h).2.symm
    obtain ⟨r,hr⟩ := Nat.modEq_iff_dvd.mp he
    have hp : (0:ℤ) < q := by positivity
    refine mem_image.mpr ⟨r,mem_Icc.mpr ⟨?_,?_⟩,?_⟩
    · apply le_of_mul_le_mul_left _ hp
      rw [←hr,mul_neg,←Nat.cast_mul]; omega
    · apply le_of_mul_le_mul_left _ hp
      rw [←hr,←Nat.cast_mul]; omega
    · unfold move;rw [←hr];omega
  apply (card_le_card hs).trans
  apply card_image_le.trans
  unfold S
  rw [Int.card_Icc];omega

theorem spread (G : Finset Two) (w : ℕ → ℝ)
    (hp : ∀ a ∈ G, 0 < times a) (hb : ∀ a ∈ G, tau (times a) ≤ B)
    (hw : ∀ n, 0 ≤ w n) :
    ∑ x ∈ G, w (times x) ≤ B * ∑ n ∈ G.image times, w n := by
  rw [mul_sum]
  apply (project_sum G _ w hw (fun _ h => mem_image_of_mem _ h) hp).trans
  apply sum_le_sum
  intro n hn
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hn
  exact mul_le_mul_of_nonneg_right (hb x hx) (hw _)

theorem adj_count (hq : 0 < q) (hp : ∀ x ∈ C.image inn, 0 < times x)
    (hb : ∀ x ∈ C.image inn, tau (times x) ≤ B) {a : Two} (ha : a ∈ hits C q y) :
    ((Adj C q y R a).card:ℝ) ≤ B*(2*(R:ℝ)+1) := by
  have hs : Adj C q y R a ⊆ C.image inn := (filter_subset _ _).trans (filter_subset _ _)
  have ht := spread _ (fun _ => 1) (fun _ h => hp _ (hs h)) (fun _ h => hb _ (hs h)) (fun _ => zero_le_one)
  simp only [sum_const,nsmul_eq_mul,mul_one] at ht
  exact ht.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast neighbors (R:=R) hq ha) (zero_le_one.trans bp))
end MX53
