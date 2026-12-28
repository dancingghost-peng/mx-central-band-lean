import Regroup54
import Range54
open Finset Filter
noncomputable section
namespace MX54
open MX MX18 MX19 MX19.Estimate MX48 MX49 MX50 MX53
open scoped FourierTransform ContDiff Classical
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 12000
open Real

variable {C : Finset Four} {Y Z : ℕ} {P : ℝ}
theorem totients (Y : ℕ) :
    ∑ v ∈ Icc 1 Y, 1/(v.totient:ℝ) ≤ (1+log Y)^2 := by
  have ha := harmonic_le_one_add_log Y
  simp only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] at ha
  have ht := moment_step Y (fun _ => 1) (fun _ => 1) (fun _ => zero_le_one)
    (fun _ => zero_le_one) (by intros;simp)
  simp only [mul_one,one_div] at ht
  apply le_trans _ (ht.trans (pow_le_pow_left₀ (sum_nonneg fun _ _ => by positivity) ha 2))
  apply sum_le_sum
  intro v hv
  have hp : 0 < v := (mem_Icc.mp hv).1
  have hf := Nat.totient_pos.mpr hp
  have he : v ≤ v.divisors.card*v.totient := by
    calc
      _ = ∑ d ∈ v.divisors, d.totient := (Nat.sum_totient _).symm
      _ ≤ ∑ _ ∈ v.divisors, v.totient := sum_le_sum fun d hd =>
        Nat.le_of_dvd hf (Nat.totient_dvd_of_dvd (Nat.dvd_of_mem_divisors hd))
      _ = _ := by rw [sum_const,smul_eq_mul]
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,tau]
  exact_mod_cast he

theorem average (ls : LS) (l : Light C Z) (hp : 0 < P)
    (s : ∀ v ∈ Icc 1 Y, Local C v Z P)
    {qs : Finset ℕ} (hs : ∀ q ∈ qs, 0 < q ∧ Y ≤ 10*q ∧ q ≤ Y) :
    (∑ q ∈ qs, ∑ y ∈ units q, (err C q y)^2) ≤
      (1+log Y)^2 * (10*((Y:ℝ)+Z/P)*(Z*B^2)) := by
  apply (regroup C hs).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right (totients Y) (by positivity))
  rw [sum_mul]
  apply sum_le_sum
  intro v hv
  obtain ⟨hv₁,hv₂⟩ := mem_Icc.mp hv
  have hy : 0 < Y := by omega
  have hvp := Nat.totient_pos.mpr hv₁
  have h₁ : (v:ℝ)*(↑(Y/v):ℝ) ≤ Y := by exact_mod_cast Nat.mul_div_le Y v
  have h₂ : (↑(Y/v):ℝ) ≤ Y := by exact_mod_cast Nat.div_le_self Y v
  apply (mul_le_mul_of_nonneg_left (blend ls l (s v hv) hp (Y/v)) (by positivity :
    0 ≤ 10*(v:ℝ)/(Y*v.totient))).trans
  rw [←mul_assoc,←mul_assoc _ (↑(Y/v):ℝ) (_+_)]
  calc
    _ ≤ (1/(v.totient:ℝ)*10)*(Y+Z/P)*(Z*B^2) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply mul_le_mul _ (add_le_add h₂ le_rfl) (by positivity) (by positivity)
      field_simp
      exact h₁
    _ = _ := by ring

end MX54
