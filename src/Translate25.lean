import Physical25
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


open ArithmeticFunction
theorem translate_norm (p q : Test) (c : ℝ) (h : ∀ u, p.f u = q.f (u+c)) (t : ℝ) :
    ‖𝓕 p.f t‖ = ‖𝓕 q.f t‖ := by
  have he : 𝓕 p.f t = (𝐞 (c*t):ℂ) * 𝓕 q.f t := by
    simp only [Real.fourier_real_eq,Circle.smul_def,smul_eq_mul]
    rw [← integral_add_right_eq_self (fun x : ℝ => (𝐞 (-(x*t)):ℂ)*q.f x) c,
      ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with x
    rw [h,← mul_assoc,← Circle.coe_mul,← AddChar.map_add_eq_mul]
    congr 3
    ring
  rw [he,norm_mul,Circle.norm_coe,one_mul]

theorem translate_mass (p q : Test) (c : ℝ) (h : ∀ u, p.f u = q.f (u+c)) (m : ℕ) :
    lineMass p m = lineMass q m := by
  unfold lineMass
  simp only [translate_norm p q c h]

theorem mob_bound (n : ℕ) : ‖(moebius n:ℂ)‖ ≤ 1 := by
  unfold moebius
  simp only [coe_mk]
  split <;> simp [norm_pow]

theorem level_count (a : Strip23) :
    RealBlock.count a ≤ (a.r.natAbs.divisors.card:ℝ) := by
  unfold RealBlock.count
  apply (sum_le_sum (fun x _ => mob_bound x.val)).trans
  rw [sum_const,card_attach,nsmul_eq_mul,mul_one]
  exact_mod_cast card_le_card (filter_subset _ _ : a.levels ⊆ a.r.natAbs.divisors)

def motherFee (p : Test) := max 1 (max (Expansion.mass p 224) (2^224*lineMass p 224))
theorem mat_price {p q : Test} {U : ℝ} (h : motherFee q ≤ U)
    (he : ∃ c : ℝ, ∀ u, p.f u = q.f (u+c)) :
    Expansion.mass p 224 ≤ U ∧ 2^224*lineMass p 224 ≤ U := by
  obtain ⟨c,hc⟩ := he
  rw [Expansion.mass,translate_mass p q c hc]
  exact max_le_iff.mp ((le_max_right ..).trans h)

end Estimate
end MX19
