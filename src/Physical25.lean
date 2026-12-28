import Profile25
open Finset
open MeasureTheory Real FourierTransform
open scoped FourierTransform ContDiff
noncomputable section
namespace MX19
set_option autoImplicit false
set_option maxHeartbeats 2200000
open MX18
open Filter
open MX
open scoped Classical
namespace Estimate


open scoped SchwartzMap
variable {I : Type} [NormedAddCommGroup I] [NormedSpace ℝ I]
namespace Profile
variable (b : Profile I)
theorem sob_bound (m : ℕ) : ∃ C : ℝ, 1 ≤ C ∧ ∀ L : ℝ, 1 ≤ L →
    ∀ f, b.Sample L f → sobCost f m ≤ C*L^m := by
  obtain ⟨C,hc,h⟩ := all_degrees (fun n C => ∀ L : ℝ, 1 ≤ L → ∀ f, b.Sample L f →
      (∫ x : Plane, ‖iteratedFDeriv ℝ n f x‖) ≤ C*L^n)
    (by
      intro i a c ha h L hl f hf
      exact (h L hl f hf).trans (mul_le_mul_of_nonneg_right ha (by positivity)))
    (fun n => by obtain ⟨A,_,ha⟩ := b.at_order n; exact ⟨A,ha⟩) m
  let B := (2:ℝ)^m * ((m:ℝ)+1)*C
  refine ⟨max 1 (2^m*B),le_max_left ..,?_⟩
  intro L hl f hf
  have ho (n : ℕ) (hn : n ≤ m) : sob f n ≤ B*L^m := by
    unfold sob
    apply le_trans (b:= (2:ℝ)^n * ∑ _ ∈ range 1 ×ˢ range (n+1), C*L^m)
    · apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply sum_le_sum
      intro a ha
      obtain ⟨a₀,a₁⟩ := mem_product.mp ha
      have hz : a.1 = 0 := by simpa using a₀
      have hi := (Nat.le_of_lt_succ (mem_range.mp a₁)).trans hn
      simp only [hz,pow_zero,one_mul]
      exact (h a.2 hi L hl _ hf).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hl hi) (by linarith))
    rw [sum_const,card_product,card_range,card_range,one_mul,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
    unfold B
    simp only [mul_assoc]
    gcongr
    norm_num
  exact (mul_le_mul_of_nonneg_left (max_le (ho 0 (Nat.zero_le _)) (ho m le_rfl))
    (by positivity : (0:ℝ) ≤ 2^m)).trans (by rw [← mul_assoc]; gcongr; exact le_max_right ..)

theorem physical_bound (m : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (L : ℝ), 1 ≤ L → ∀ (D : Finset ℕ) (F : Sheet),
    (∀ i ∈ insert 0 D, b.Sample L (F i)) → physical D F m ≤ C*L^m := by
  obtain ⟨C,hc,h⟩ := b.sob_bound m
  refine ⟨1+C,by linarith,?_⟩
  intro L hl D F hf
  rw [physical,add_mul,one_mul]
  apply add_le_add (one_le_pow₀ hl)
  apply sup'_le
  intro i hi
  exact max_le (by positivity) (h L hl _ (hf i hi))
end Profile
end Estimate
end MX19
