import Edges74
import Mix74
import Zero74
open Finset Filter
noncomputable section
namespace MX74
open MX MX19 MX19.Estimate MX73.Shift
open MX54 (nearInt)
open Real
open scoped FourierTransform Classical ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 20000
variable {H d X M N p r h k U V w T : ℕ} {P : Finset ℕ}

open MX19.Estimate.Spec
variable {e e' : ℕ × ℕ}
def factor (N d T : ℕ) := bill (2*N) d T ^ 2 * ((d.divisors.card:ℝ)*√d)

theorem factor_pos (N d T : ℕ) : 0 ≤ factor N d T := by unfold factor;positivity

theorem bill_mono (hd : 0 < d) {i : ℕ} (hi : i ≤ T) (N : ℕ) :
    bill N d i ≤ bill N d T := by
  have := Real.log_nonneg (by exact_mod_cast hd : 1 ≤ (d:ℝ))
  unfold bill;gcongr

theorem corr_ne (W : Weil42) (hd : 0 < d) (hx : X.Coprime d) (a : Range d r P)
    (he : e ∈ edges P) (he' : e' ∈ edges P) (N : ℕ)
    (hne : det d (prod e) (prod e') h k ≠ 0) :
    ‖corr N d X e e' h k‖ ≤ factor N d (lim r)*√|(det d (prod e) (prod e') h k:ℝ)| := by
  have v := valid a he
  have v' := valid a he'
  obtain ⟨hp,hq⟩ := Nat.coprime_mul_iff_left.mp v.cop
  obtain ⟨hp',hq'⟩ := Nat.coprime_mul_iff_left.mp v'.cop
  have hf : Cyclic (e.1*e'.1) (L d X e e' h k) := mix_period v.one.pos v'.one.pos _ _
  have hg : Cyclic (e.2*e'.2) (R d X e e' h k) := mix_period v.two.pos v'.two.pos _ _
  rw [corr_eq hd v v',factor,mul_assoc,sq]
  apply (complete_bound W hd (Nat.coprime_mul_iff_left.mpr ⟨hp,hp'⟩)
    (Nat.coprime_mul_iff_left.mpr ⟨hq,hq'⟩) hf hg (2*N) _).trans
  obtain ⟨h1,h2⟩ := cross a he he'
  exact mul_le_mul (mul_le_mul (bill_mono hd h1 _) (bill_mono hd h2 _)
    (bill_nn hd _ _) (bill_nn hd _ _)) (simple v.cop v'.cop hx hne)
    (by unfold cost;positivity) (by rw [←sq];positivity)

def total (M N d X : ℕ) (e e' : ℕ × ℕ) :=
  ∑ h ∈ primitive d (prod e), ∑ k ∈ primitive d (prod e'),
    rate M (d*prod e) h * rate M (d*prod e') k * ‖corr N d X e e' h k‖

def Z (M N d T : ℕ) := 6*N^2/(d:ℝ) * (4*((d:ℝ)*T/M)*(1+log (d*T:ℝ)))
def Y (N d T : ℕ) := factor N d T * (48*(T:ℝ)^3*(1+log (d*T:ℝ))^2)

theorem total_bound (W : Weil42) (hd : 0 < d) (hm : d ≤ M) (hn : d ≤ N)
    (hx : X.Coprime d) (a : Range d r P) (he : e ∈ edges P) (he' : e' ∈ edges P) :
    total M N d X e e' ≤ (if prod e = prod e' then Z M N d (lim r) else 0) + Y N d (lim r) := by
  have v := valid a he
  have v' := valid a he'
  have ht := (bounds a he).2
  have ht' := (bounds a he').2
  have hb := zero_bound hd hm v.pos v'.pos ht
  have hc := det_cost hd hm v.pos v'.pos ht ht'
  have hi := mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 6*N^2/(d:ℝ))
  have hj := mul_le_mul_of_nonneg_left hc (factor_pos N d (lim r))
  rw [mul_ite,mul_zero] at hi
  apply le_trans _ (add_le_add hi hj)
  simp only [total,mul_sum,←sum_add_distrib]
  apply sum_le_sum
  intro h _
  apply sum_le_sum
  intro k _
  have h1 := rate_pos M (d*prod e) h
  have h2 := rate_pos M (d*prod e') k
  rw [MX74.diagonal]
  split
  next h0 =>
    rw [h0,Int.cast_zero,abs_zero,Real.sqrt_zero,zero_mul,zero_mul,mul_zero,add_zero,mul_comm (6*_ / _)]
    exact mul_le_mul_of_nonneg_left (corr_zero hd hn ..) (mul_nonneg h1 h2)
  next h0 =>
    rw [mul_zero,zero_add]
    exact (mul_le_mul_of_nonneg_left (corr_ne W hd hx a he he' N h0)
      (mul_nonneg h1 h2)).trans (le_of_eq (by ring))

end MX74
