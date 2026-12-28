import Mass50
import Ramanujan50
import Bins49
open Finset Filter
noncomputable section
namespace MX50
open MX MX18 MX19 MX19.Estimate MX48 MX49
open scoped FourierTransform ContDiff Classical
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 18000

open Real FourierTransform
def term (_Q : ℕ) (p : ℕ → Test) (w : ℕ → ℂ) (P : ℕ) (z : ℤ) (k : ℕ) :=
  w k * ((((k*P:ℕ):ℂ)⁻¹ * 𝓕 (p k).f 0) * signedKl z 0 (k*P))

theorem dual_at_zero (p : Test) (k j v : ℕ) (u z : ℤ) :
    dual23 p (k*j) v u z 0 =
    ((((k*(j*v):ℕ):ℂ)⁻¹ * 𝓕 p.f 0) * signedKl z 0 (k*(j*v))) := by
  simp [dual23,Nat.mul_assoc]

theorem ram_any {z : ℤ} (S : Finset ℕ) {M P : ℕ}
    (hs : ∀ k ∈ S, 0 < k ∧ k ≤ M) (hp : 0 < P) (hz : 0 < z.natAbs) :
    ∑ k ∈ S, ‖signedKl z 0 (k*P)‖ ≤ (M:ℝ)*P*z.natAbs.divisors.card := by
  let T := S.image (·*P)
  have ht : ∀ t ∈ T, 0 < t ∧ t ≤ M*P := by
    intro t h
    obtain ⟨k,hk,rfl⟩ := mem_image.mp h
    exact ⟨Nat.mul_pos (hs k hk).1 hp,Nat.mul_le_mul_right _ (hs k hk).2⟩
  have hi : Set.InjOn (·*P) (S : Set ℕ) := fun _ _ _ _ he => Nat.eq_of_mul_eq_mul_right hp he
  have hh := ram_sum T ht (P:=1) (by decide) hz (Nat.coprime_one_left _)
  unfold T at hh
  rw [sum_image hi,Nat.cast_mul] at hh
  simpa only [mul_one] using hh

variable {S : Finset ℕ} {p : ℕ → Test} {w : ℕ → ℂ} {P Q K : ℕ} {z : ℤ}
theorem column_cauchy (hp : 0 < P) (hk : 0 < K)
    (hs : ∀ k ∈ S, K ≤ 2*k) (hw : ∀ k ∈ S, ‖w k‖ ≤ 1)
    (hf : ∀ k ∈ S, ‖𝓕 (p k).f 0‖ ≤ 500*(Q:ℝ)) :
    ∑ k ∈ S, ‖term Q p w P z k‖ ≤
    (1000*Q/((K:ℝ)*P)) * ∑ k ∈ S, ‖signedKl z 0 (k*P)‖ := by
  rw [mul_sum]
  apply sum_le_sum
  intro k h
  have h₀ := hs k h
  have hl : 0 < k := by omega
  rw [term,norm_mul,norm_mul,norm_mul,norm_inv,Complex.norm_natCast]
  apply (mul_le_of_le_one_left (by positivity) (hw _ h)).trans
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  rw [← div_eq_inv_mul,Nat.cast_mul,div_le_div_iff₀ (by positivity) (by positivity)]
  have hm : (K:ℝ) ≤ 2*k := by exact_mod_cast h₀
  calc
    _ ≤ 500*(Q:ℝ)*(2*k*P) := by gcongr; exact hf k h
    _ = _ := by ring

theorem norm_triv (z : ℤ) (c : ℕ) : ‖signedKl z 0 c‖ ≤ c := by
  unfold signedKl
  apply (norm_sum_le _ _).trans
  have hh : (unitsK c).card ≤ c := (card_filter_le _ _).trans (card_range _).le
  simp only [Circle.norm_coe,sum_const,nsmul_eq_mul,mul_one]
  exact_mod_cast hh

theorem col_triv (hp : 0 < P) (hs : ∀ k ∈ S, 0 < k ∧ k ≤ 5*K)
    (hw : ∀ k ∈ S, ‖w k‖ ≤ 1)
    (hf : ∀ k ∈ S, ‖𝓕 (p k).f 0‖ ≤ 500*(Q:ℝ)) :
    ∑ k ∈ S, ‖term Q p w P z k‖ ≤ 2500*(Q:ℝ)*K := by
  have hh : S ⊆ Icc 1 (5*K) := fun k h => mem_Icc.mpr (hs k h)
  have he : (S.card:ℝ) ≤ 5*K := by exact_mod_cast (card_le_card hh).trans (by simp)
  apply le_trans (b:=∑ _k ∈ S, 500*(Q:ℝ))
  · apply sum_le_sum
    intro k h
    have hl := (hs k h).1
    rw [term,norm_mul,norm_mul,norm_mul,norm_inv,Complex.norm_natCast]
    apply (mul_le_of_le_one_left (by positivity) (hw _ h)).trans
    apply (mul_le_mul_of_nonneg_left (norm_triv z (k*P)) (by positivity)).trans
    rw [mul_comm _ ((k*P:ℕ):ℝ),← mul_assoc,mul_inv_cancel₀ (by positivity),one_mul]
    exact hf k h
  · rw [sum_const,nsmul_eq_mul]
    linarith [mul_le_mul_of_nonneg_right he (Nat.cast_nonneg (α:=ℝ) Q)]
end MX50
