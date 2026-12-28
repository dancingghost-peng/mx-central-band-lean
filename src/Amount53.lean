import Cap53
import Counts53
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

def globalCap (H i d : ℕ) :=
  √((logScale H)^161*((logScale H)^161*(2*(Qs d).n*((M H i).n*logScale H))*nearCap H i d))

theorem algebra {L H M N Q : ℝ} (hl : 1 ≤ L) (hh : 0 ≤ H) (hq : 0 < Q) (hm : M*N ≤ H)
    (hl' : 2 ≤ L) :
    √(L^161*(L^161*(2*Q*(M*L))*(H*(N/Q)/L^390))) ≤ H/L^30 := by
  have hp : 0 < L := by linarith
  apply (Real.sqrt_le_iff).mpr
  refine ⟨by positivity,?_⟩
  calc
    _ = (2*H*(M*N))/L^67 := by field_simp
    _ ≤ (2*H*H)/L^67 := by gcongr
    _ ≤ _ := by
      rw [div_pow,←pow_mul,show 30*2 = (60:ℕ) by decide,div_le_div_iff₀ (by positivity) (by positivity)]
      have hh' : 2 ≤ L^7 := hl'.trans (le_self_pow₀ hl (by decide))
      calc
        _ = (H^2*L^60)*2 := by ring
        _ ≤ (H^2*L^60)*L^7 := by gcongr
        _ = _ := by ring

theorem outer53 (f : Frame H i d) (a : Room H) (hX : X < 2*H) (hw : 0 < width H)
    (hq : ∀ q ∈ Q, 1 < q) (hd : 400 ≤ D) (t : ℕ) :
    |amountRest H i hw X hq d D t - amount53 H i hw X hq d t| ≤ (H:ℝ)/(logScale H)^30 := by
  have hl := a.pos
  apply le_trans (b:=globalCap H i d)
  · unfold amountRest amount53 globalCap
    dsimp only
    rw [add_sub_add_right_eq_sub,add_sub_add_right_eq_sub]
    apply roots
    apply gdiff (by positivity) (by positivity) (by unfold nearCap MX50.rate; positivity)
    · change (({i} : Finset ℕ).card:ℝ)*(2*width H)^4 ≤ _
      rw [card_singleton,Nat.cast_one,one_mul]
      exact fine a
    · exact (fine_count a hw X i t).2
    · intro k _
      refine ⟨by unfold beta2;positivity,?_⟩
      apply mul_le_mul (q_count Q d) _ (by unfold beta2;positivity) (by positivity)
      apply (MX53.beta f hw X k).trans
      rw [mul_comm 5, mul_assoc]
      exact mul_le_mul_of_nonneg_left a.mul (Nat.cast_nonneg _)
    · exact fun k _ => MX53.bill_le f a hX hw k hq hd
  exact algebra a.oneL (Nat.cast_nonneg _) (by exact_mod_cast (Qs d).pos)
    (by exact_mod_cast volume f) (by linarith [a.large])
end MX53
