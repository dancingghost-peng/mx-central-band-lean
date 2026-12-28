import Orth54
open Finset Filter
noncomputable section
namespace MX54
open MX MX18 MX19 MX19.Estimate MX48 MX49 MX50 MX53
open scoped FourierTransform ContDiff Classical
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 12000
open Real

open DirichletCharacter
variable {q : ℕ} {C : Finset Four}
theorem orth_sum [NeZero q] (w : ℕ → ℝ) :
    (∑ χ : Ch q, ‖∑ y ∈ units q, (w y:ℂ)*χ y‖^2) =
    q.totient * ∑ y ∈ units q, w y^2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum,Complex.sq_norm,←Complex.mul_conj,Complex.ofReal_mul,
    Complex.ofReal_natCast,Complex.ofReal_pow]
  have e (χ : Ch q) :
      (∑ y ∈ units q, (w y:ℂ)*χ y) * (starRingEnd ℂ) (∑ y ∈ units q, (w y:ℂ)*χ y) =
      ∑ y ∈ units q, ∑ z ∈ units q, (w y:ℂ)*w z*((starRingEnd ℂ) (χ y)*χ z) := by
    rw [mul_comm,map_sum,sum_mul]
    apply sum_congr rfl
    intro y _
    rw [map_mul,Complex.conj_ofReal,mul_sum]
    apply sum_congr rfl
    intros
    ring
  simp only [e]
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro y hy
  rw [sum_comm,sum_eq_single_of_mem y hy]
  · rw [←mul_sum,unit_orth hy hy,if_pos rfl]
    ring
  intro z hz hn
  rw [←mul_sum,unit_orth hy hz,if_neg (Ne.symm hn),mul_zero]

theorem variance (C : Finset Four) (hq : 0 < q) :
    ∑ y ∈ units q, (err C q y)^2 =
      (∑ χ ∈ (univ : Finset (Ch q)).erase 1, ‖wave C χ‖^2) / q.totient := by
  have : NeZero q := ⟨hq.ne'⟩
  have hp : 0 < (q.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq
  have h := orth_sum (q:=q) (fun y => ((hits C q y).card:ℝ))
  simp only [Complex.ofReal_natCast,← wave_eq C hq] at h
  have ho : wave C (1 : Ch q) = ((MX19.center C q * q.totient:ℝ):ℂ) := by
    rw [wave_eq C hq,←total_hits C hq,Complex.ofReal_sum]
    apply sum_congr rfl
    intro y hy
    rw [MulChar.one_apply ((ZMod.isUnit_iff_coprime ..).mpr (mem_filter.mp hy).2),mul_one,
      Complex.ofReal_natCast]
  rw [←sum_erase_add _ _ (mem_univ (1 : Ch q)),ho,Complex.norm_real,Real.norm_eq_abs,sq_abs] at h
  rw [eq_div_iff hp.ne']
  simp only [err_hits,sub_sq,sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,unit_card,
    ←sum_mul,←mul_sum,total_hits C hq]
  linarith

end MX54
