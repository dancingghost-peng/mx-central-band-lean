import Group77
open Finset Filter
noncomputable section
namespace MX78
open MX MX19 MX19.Estimate MX19.Estimate.Spec
open MX48 (tile low high Ax oriented Perm moduli bands band)
open MX55 (active55 size)
open MX72 (keep Central)
open Real
open scoped FourierTransform Classical ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 20000
variable {H d X M N k j D p r t n m l u q v Y R Z w y z W : ℕ}
variable {e : Ax} {x : Four} {B : ℝ} {P Q : Finset ℕ}
open MX77 (m0 n0 J bigAt colsAt freeCost y0 d0 breadth admissible)
open MX48 (cut rough)
variable {A : Finset Four} {a b : Four}

def spoiled (Y X : ℕ) := (Ico 1 X).filter (fun n => ∃ p ∈ X.primeFactors, Y < p ∧ p ∣ n)

theorem factor_count (hx : 0<X) : (X.primeFactors.card:ℝ) ≤ 2*log X := by
  have ha : 2^X.primeFactors.card ≤ X := by
    have h := Nat.le_of_dvd hx (Nat.prod_primeFactors_dvd X)
    apply le_trans _ h
    rw [← prod_const]
    exact prod_le_prod' (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
  have he := log_le_log (by positivity) (by exact_mod_cast ha :
    (2:ℝ)^X.primeFactors.card ≤ X)
  rw [log_pow] at he
  nlinarith [log_two_gt_d9,Nat.cast_nonneg (α:=ℝ) X.primeFactors.card]

theorem spoiled_bound (Y : ℕ) (hx : 0<X) :
    ((spoiled Y X).card:ℝ) ≤ X * (2 * log X / ((Y:ℝ)+1)) := by
  have hs : spoiled Y X ⊆ (X.primeFactors.filter fun p => Y < p).biUnion
      (fun p => (Icc 1 (X/p)).image (fun i => i*p)) := by
    intro n hn
    obtain ⟨hn,p,hp,hg,h⟩ := mem_filter.mp hn
    obtain ⟨ha,hb⟩ := mem_Ico.mp hn
    exact mem_biUnion.mpr ⟨p,mem_filter.mpr ⟨hp,hg⟩,mem_image.mpr ⟨n/p,
      mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd ha h) (by omega),
      Nat.div_le_div_right hb.le⟩,Nat.div_mul_cancel h⟩⟩
  apply (Nat.cast_le.mpr ((card_le_card hs).trans card_biUnion_le)).trans
  rw [Nat.cast_sum]
  apply le_trans (b:=∑ _ ∈ X.primeFactors.filter (fun p => Y < p), (X:ℝ)/(Y+1))
  · apply sum_le_sum
    intro p hp
    apply (Nat.cast_le.mpr card_image_le).trans
    rw [Nat.card_Icc,Nat.add_sub_cancel]
    apply Nat.cast_div_le.trans
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (by exact_mod_cast (show Y+1 ≤ p from (mem_filter.mp hp).2))
  rw [sum_const,nsmul_eq_mul,←mul_div_assoc,mul_comm _ (X:ℝ),mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    ((Nat.cast_le.mpr (card_filter_le _ _)).trans (factor_count hx)) (by positivity)) (by positivity)

theorem tiny_spoiled (T : ℝ) : ∀ᶠ H : ℕ in atTop, ∀ X, H ≤ X → X < 2*H →
    ((spoiled (y0 H) X).card:ℝ) ≤ X * logScale H^(-T) := by
  filter_upwards [MX53.room53,MX76.grow76.eventually
    (MX76.exceed (by norm_num [MX77.lower] : 0<MX77.lower) (T+2))] with H h he
  intro X hl hu
  have h0 : 0 < X := by have := h.big;omega
  have hp := h.pos
  have hi : 2 ≤ logScale H := by linarith [h.large]
  have hh : log X ≤ logScale H := log_le_log (by positivity) (by exact_mod_cast hu.le)
  have hd := MX76.sucfl (logScale H^MX77.lower)
  push_cast at hd
  apply (spoiled_bound (y0 H) h0).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Real.rpow_neg hp.le,←one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  apply le_trans _ hd
  apply le_trans (mul_le_mul_of_nonneg_right
    (show 2*log X ≤ logScale H^(2:ℝ) by rw [Real.rpow_two];nlinarith)
    (Real.rpow_nonneg hp.le T))
  rw [←Real.rpow_add hp,Real.rpow_def_of_pos hp,exp_le_exp]
  linarith
end MX78
