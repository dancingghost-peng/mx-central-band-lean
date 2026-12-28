import End54
open Finset Filter
noncomputable section
namespace MX55
open MX MX18 MX19 MX19.Estimate MX48 MX49 MX50 MX53 MX54
open scoped FourierTransform ContDiff Classical
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000
open Real
variable {H W X i d t n : ℕ} {hw : 0 < W} {Q : Finset ℕ} {b : ℝ}

def multiples55 (H d : ℕ) := ((range H).filter fun j => d ∣ j+1).image (·+1)
theorem has_multiple (hn : 0 < n) (hu : n ≤ H) (hd : d ∣ n) :
    n ∈ multiples55 H d := by
  exact mem_image.mpr ⟨n-1,mem_filter.mpr ⟨mem_range.mpr (by omega),by rwa [Nat.sub_add_cancel hn]⟩,
    Nat.sub_add_cancel hn⟩

theorem number (H d : ℕ) : ((multiples55 H d).card:ℝ) ≤ H/(d:ℝ) := by
  apply (Nat.cast_le.mpr (card_image_le (s:=(range H).filter fun j => d ∣ j+1)
    (f:=fun j => j+1))).trans
  rw [Nat.card_multiples]
  exact Nat.cast_div_le

def bad1 (H X : ℕ) :=
  (X.divisors.filter fun (p : ℕ) => MX48.cut H < (p:ℝ)).biUnion (multiples55 H)
def bad2 (H : ℕ) :=
  ((Icc 1 H).filter fun (p : ℕ) => MX48.cut H < (p:ℝ)).biUnion fun p => multiples55 H (p*p)

theorem shared_count (a : Room H) (hd : Divs H) (hX : X < 2*H) :
    ((bad1 H X).card:ℝ) ≤ T H*(H/MX48.cut H) := by
  have hp := a.big
  have he : X ≤ H^8 := (show X ≤ H^2 by nlinarith).trans
    (Nat.pow_le_pow_right (by omega) (by decide))
  have hh : 0 < H := by omega
  have hc : 0 < MX48.cut H := by unfold MX48.cut;positivity
  let S := X.divisors.filter fun (p : ℕ) => MX48.cut H < (p:ℝ)
  have hs : (S.card:ℝ) ≤ T H := (Nat.cast_le.mpr (card_filter_le ..)).trans (hd X he)
  unfold bad1
  apply (Nat.cast_le.mpr card_biUnion_le).trans
  rw [Nat.cast_sum]
  apply le_trans _ (mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ (H:ℝ)/MX48.cut H))
  rw [← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro p h
  exact (number H p).trans (div_le_div_of_nonneg_left (by positivity) hc (mem_filter.mp h).2.le)

theorem square_count (a : Room H) :
    ((bad2 H).card:ℝ) ≤ T H*(H/MX48.cut H) := by
  have hh : 0 < H := by have := a.big;omega
  have hc : 0 < MX48.cut H := by unfold MX48.cut;positivity
  have h := harmonic_le_one_add_log H
  simp only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] at h
  have h₁ : 1+log H ≤ T H := by
    apply le_trans _ a.drift
    apply le_trans _ (pow_le_pow_right₀ a.oneL (by decide : 2 ≤ 400))
    nlinarith [a.large,a.lo]
  unfold bad2
  apply (Nat.cast_le.mpr card_biUnion_le).trans
  rw [Nat.cast_sum]
  apply le_trans _ (mul_le_mul_of_nonneg_right (h.trans h₁) (by positivity : 0 ≤ (H:ℝ)/MX48.cut H))
  rw [sum_mul]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (filter_subset (fun p : ℕ => MX48.cut H < (p:ℝ)) (Icc 1 H)) (fun _ _ _ => by positivity))
  apply sum_le_sum
  intro p hp
  have hl := (mem_filter.mp hp).2
  apply (number H (p*p)).trans
  rw [Nat.cast_mul,←div_div,inv_mul_eq_div]
  have he : 0 < (p:ℝ) := hc.trans hl
  exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_left (by positivity) hc hl.le) he.le

theorem exceptional (a : Room H) (hd : Divs H) (hX : X < 2*H) :
    ((bad1 H X ∪ bad2 H).card:ℝ) ≤ 2*(T H*(H/MX48.cut H)) := by
  apply (Nat.cast_le.mpr (card_union_le ..)).trans
  rw [Nat.cast_add,two_mul]
  exact add_le_add (shared_count a hd hX) (square_count a)

end MX55
