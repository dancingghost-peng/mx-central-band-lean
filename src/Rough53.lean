import Moment53
open Finset Filter
noncomputable section
namespace MX53
open MX MX18 MX19 MX19.Estimate MX48 MX49
open scoped FourierTransform ContDiff Classical
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 18000
open Real MX50 MX52A
variable {H W X i d R : ℕ} {hw : 0 < W} {κ : Key} {Q : Finset ℕ} {hq : ∀ q ∈ Q, 1 < q}

variable {j v U D : ℕ} {r : ℤ}

def B : ℝ := 2^24
theorem bp : 1 ≤ B := by unfold B;norm_num

theorem few {n : ℕ} (hh : (1:ℝ) < H) (hn : 0 < n) (hu : n ≤ H^3)
    (hr : MX48.rough (MX48.cut H) n) : (n.divisors.card:ℝ) ≤ B := by
  let Ω := ∑ p ∈ n.primeFactors, n.factorization p
  have hp := zero_lt_one.trans hh
  have h₁ : (MX48.cut H)^Ω ≤ (n:ℝ) := by
    have he : ∏ p ∈ n.primeFactors, (p:ℝ)^(n.factorization p) = (n:ℝ) := by
      have h := Nat.prod_primeFactors_coe_pow_factorization hn.ne'
      rw [← Finset.prod_attach n.primeFactors (fun p => (p:ℝ)^(n.factorization p))]
      exact_mod_cast h.symm
    apply le_trans _ he.le
    unfold Ω
    rw [←prod_pow_eq_pow_sum]
    apply prod_le_prod (fun p _ => by unfold MX48.cut; positivity)
    exact fun p h => pow_le_pow_left₀ (by unfold MX48.cut; positivity) (hr p h).le _
  have h₂ := h₁.trans (by exact_mod_cast hu : (n:ℝ) ≤ (H:ℝ)^3)
  rw [MX48.cut,←rpow_mul_natCast hp.le,←rpow_natCast] at h₂
  have h₃ : (13/100:ℝ)*Ω ≤ ((3:ℕ):ℝ) := by
    by_contra! hl
    exact h₂.not_gt (rpow_lt_rpow_of_exponent_lt hh hl)
  have h₄ : Ω ≤ 24 := by exact_mod_cast (by push_cast at h₃;linarith : (Ω:ℝ) ≤ 24)
  apply le_trans _ (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) h₄)
  unfold Ω
  rw [Nat.card_divisors hn.ne',Nat.cast_prod,←prod_pow_eq_pow_sum]
  exact prod_le_prod (fun _ _ => Nat.cast_nonneg _)
    (fun p _ => by exact_mod_cast (show n.factorization p+1 ≤ 2^n.factorization p from Nat.lt_two_pow_self))

theorem rough_prod {x y : ℕ} (hx : MX48.rough (MX48.cut H) x) (hy : MX48.rough (MX48.cut H) y) :
    MX48.rough (MX48.cut H) (x*y) := by
  intro p hp
  obtain ⟨ha,hb,hc⟩ := Nat.mem_primeFactors.mp hp
  rcases ha.dvd_mul.mp hb with h|h
  · exact hx p (Nat.mem_primeFactors.mpr ⟨ha,h,left_ne_zero_of_mul hc⟩)
  exact hy p (Nat.mem_primeFactors.mpr ⟨ha,h,right_ne_zero_of_mul hc⟩)

theorem live {a : Two} (h : a ∈ (cell H i hw X κ).image inn) :
    1 < times a ∧ (times a).Coprime X ∧ MX48.rough (MX48.cut H) (times a) ∧
      times a ∈ (N H i).span := by
  obtain ⟨⟨ha,h₁⟩,⟨hb,h₂⟩,_⟩ := inn_info h
  refine ⟨one_lt_mul_of_lt_of_le ha hb.le,?_,rough_prod h₁ h₂,(inner_span h).1.1⟩
  obtain ⟨x,hx,rfl⟩ := mem_image.mp h
  exact (mem_filter.mp (mem_filter.mp hx).1).2.1
end MX53
