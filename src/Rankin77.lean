import Exit76
open Finset Filter
noncomputable section
namespace MX77
open MX MX19 MX19.Estimate MX19.Estimate.Spec
open MX48 (tile low high Ax oriented Perm moduli bands band)
open MX55 (active55 size)
open MX72 (keep D Central)
open Real
open scoped FourierTransform Classical ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 20000
variable {H d X M N k j U p r t n m l u q v Y R Z w y z W : ℕ}
variable {e : Ax} {x : Four} {B : ℝ} {P Q : Finset ℕ}

open MX75 (rho rho_nn factor mass)
open MX76 (smooth)
variable {σ : ℝ}

theorem tilted (hs : σ < 1) (hp : p.Prime) : ‖rho (-σ) p‖ < 1 := by
  rw [Real.norm_eq_abs,abs_of_nonneg (rho_nn ..)]
  have ht : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  change exp (- -σ*log p) / p < 1
  rw [neg_neg,div_lt_one (by linarith)]
  exact (exp_lt_exp.mpr (by nlinarith [log_pos ht] : σ * log p < log p)).trans_eq
    (exp_log (by linarith))

theorem local_tilt (hs : 0 ≤ σ) (ht : σ < 1) (hy : σ*log Y ≤ 1/4)
    (hp : p ∈ (Y+1).primesBelow) :
    (1-rho (-σ) p)⁻¹ ≤ (factor p)^2 := by
  obtain ⟨hm,h⟩ := Nat.mem_primesBelow.mp hp
  have hh : (2:ℝ) ≤ p := by exact_mod_cast h.two_le
  have hz : (0:ℝ) < p := by linarith
  have he : σ*log p ≤ 1/4 :=
    (mul_le_mul_of_nonneg_left (log_le_log hz (Nat.cast_le.mpr (show p ≤ Y by omega))) hs).trans hy
  have ha : exp (σ*log p) ≤ 3/2 := by
    have hi := add_one_le_exp (-(σ*log p))
    rw [exp_neg] at hi
    have hm := mul_le_mul_of_nonneg_left hi (exp_pos (σ*log p)).le
    rw [mul_inv_cancel₀ (exp_pos _).ne'] at hm
    nlinarith [exp_pos (σ*log p)]
  rw [MX75.factor,inv_pow]
  have hi : rho (-σ) p < 1 := (le_abs_self _).trans_lt (by rw [←Real.norm_eq_abs];exact tilted ht h)
  apply (inv_le_inv₀ (by linarith : 0 < 1-rho (-σ) p) (by
    have h₁ : 0 < 1-1/(p:ℝ) := sub_pos.mpr ((div_lt_one hz).mpr (by linarith))
    positivity : 0 < (1-1/(p:ℝ))^2)).mpr
  change _ ≤ 1-exp (- -σ*log p)/p
  rw [neg_neg]
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right ha hz.le]

theorem tilted_sum (hs : 0 ≤ σ) (ht : σ < 1) (hy : σ*log Y ≤ 1/4) (N : ℕ) :
    (∑ n ∈ smooth Y N, rho (-σ) n) ≤ (mass Y)^2 := by
  have hf := (EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_geometric
    (f:=rho (-σ)) (fun {_} hp => tilted ht hp) (Y+1)).2
  let F := (smooth Y N).attach
  let g : {n // n ∈ smooth Y N} → (Y+1).smoothNumbers :=
    fun n => ⟨n.1,(mem_filter.mp n.2).2⟩
  have hh := (hf.summable.sum_le_tsum (F.image g) (fun n _ => rho_nn ..)).trans_eq hf.tsum_eq
  rw [sum_image (show Set.InjOn g ↑F from fun _ _ _ _ h =>
    Subtype.ext (congrArg (fun n : (Y+1).smoothNumbers => (n:ℕ)) h))] at hh
  rw [←Finset.sum_attach (smooth Y N) (fun n => rho (-σ) n)]
  apply hh.trans
  rw [mass,←prod_pow]
  apply prod_le_prod _ (fun p hp => local_tilt hs ht hy hp)
  intro p hp
  have h := tilted ht (Nat.mem_primesBelow.mp hp).2
  rw [Real.norm_eq_abs,abs_of_nonneg (rho_nn ..)] at h
  exact inv_nonneg.mpr (by linarith)

end MX77
