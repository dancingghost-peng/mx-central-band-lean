import Wall76
import Pool76
open Finset Filter
noncomputable section
namespace MX76
open MX MX19 MX19.Estimate MX19.Estimate.Spec
open MX72 (centralTags keep)
open MX75 (mass)
open Real
open scoped FourierTransform Classical ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 20000
variable {H d X M N l u R Z r W k t Y v n m p q : ℕ} {P Q : Finset ℕ} {B : ℝ}

open MX72 (carrier pass)
variable {S : Finset Four} {x : Four}

variable {z : ℕ}
def clearBill (H u Y r : ℕ) :=
  32*(u:ℝ) * ((exp 4*(1+log Y)) * (2*(2:ℝ)^r)) / logScale H

theorem count_clear (a : MX53.Room H) (hy : 1 < Y) (hz : 0 < Z)
    (hu : u ≤ (Z+1)^r) (hq : Q ⊆ Icc 1 u)
    (ha : ∀ q ∈ Q, clean Y Z q) (hc : ∀ q ∈ Q, cubeless q)
    (hl : ∀ q ∈ Q, logScale H/4 ≤ log q) :
    (Q.card:ℝ) ≤ clearBill H u Y r := by
  have hf : (Q.card:ℝ)*(logScale H/4) ≤ ∑ q ∈ Q, log q := by
    rw [←nsmul_eq_mul,←sum_const]
    exact sum_le_sum hl
  have h := hf.trans (all_log hz hu hq ha hc)
  have hm := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (MX75.upper_mass hy) (by positivity : (0:ℝ) ≤ 2*2^r)) (by positivity : (0:ℝ) ≤ 8*u)
  rw [clearBill,le_div_iff₀ a.pos]
  linarith only [h.trans hm]

theorem tax (hz : 1 < z) (hl : 1 ≤ log z) (hm : log H ≤ z)
    (ha : 0 < l) (hb : u ≤ H) (hs : Q ⊆ Icc l u) :
    (∑ v ∈ Q, 1/(v.totient:ℝ)) ≤ Q.card * (MX75.budgetPhi z / l) := by
  have hp : 0 ≤ MX75.budgetPhi z := by
    have h : 0 ≤ log z := by linarith
    unfold MX75.budgetPhi;positivity
  rw [←nsmul_eq_mul,←sum_const]
  apply sum_le_sum
  intro v hv
  obtain ⟨h1,h2⟩ := mem_Icc.mp (hs hv)
  rw [one_div]
  exact (MX75.flat_phi hz hl hm (ha.trans_le h1) (h2.trans hb)).trans
    (div_le_div_of_nonneg_left hp (by positivity) (Nat.cast_le.mpr h1))

theorem pool_bound (a : MX53.Room H) (ht : t ≤ H/2) (X : ℕ) (B : ℝ) :
    ((pool H X t B).card:ℝ) ≤ MX72.C0 H B := by
  have he := pool_sum H X t B (fun _ => 1)
  simp only [sum_const,nsmul_eq_mul,mul_one] at he
  rw [he]
  apply le_trans _ (MX72.central_mass a ht B)
  exact sum_le_sum fun _ _ => Nat.cast_le.mpr (card_filter_le ..)

end MX76
