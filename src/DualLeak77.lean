import Vanish77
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

theorem tot (hs : Q ⊆ Icc 1 X) (hx : 0<X) :
    (∑ q ∈ Q, 1/(q.totient:ℝ)) ≤ 2*(1+log X)^2 := by
  have ha := harmonic_le_one_add_log X
  simp only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] at ha
  have hu := log_nonneg (by exact_mod_cast hx : (1:ℝ) ≤ X)
  rw [sq,←mul_assoc]
  apply le_trans _ (mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ 2*(1+log X)))
  rw [mul_sum]
  apply le_trans (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity))
  apply sum_le_sum
  intro q hq
  obtain ⟨hl,hr⟩ := mem_Icc.mp hq
  have hp : 0 < (q:ℝ) := by exact_mod_cast hl
  have hm := (MX74.phi hl).trans (by linarith [log_le_log hp (Nat.cast_le.mpr hr)] :
      2*(1+log q) ≤ 2*(1+log X))
  rw [←div_eq_mul_inv,le_div_iff₀ hp,one_div, mul_comm,←div_eq_mul_inv]
  exact hm

theorem unitprice (hn : n ∈ Ico 1 X) (hs : Q ⊆ Icc 1 X) :
    (∑ q ∈ Q, |residue X q n|) ≤ MX53.tau (X-n) + 2*(1+log X)^2 := by
  obtain ⟨hl,hu⟩ := mem_Ico.mp hn
  apply (sum_le_sum (fun q _ => MX76.single_residue hu.le q)).trans
  rw [sum_add_distrib,←sum_filter,sum_const,nsmul_eq_mul,mul_one]
  apply add_le_add _ (tot hs (by omega))
  unfold MX53.tau
  apply Nat.cast_le.mpr
  apply card_le_card
  intro q hq
  exact Nat.mem_divisors.mpr ⟨(mem_filter.mp hq).2,by omega⟩

def load77 (Y D X : ℕ) (Q : Finset ℕ) :=
  ∑ n ∈ leak Y D X, MX53.tau n^2 * ∑ q ∈ Q, |residue X q n|

theorem dualprice (hn : n ∈ Ico 1 X) (hs : Q ⊆ Icc 1 X) :
    MX53.tau n^2 * (∑ q ∈ Q, |residue X q n|) ≤ (1+2*(1+log X)^2)*burden X n := by
  let a := MX53.tau n
  let b := MX53.tau (X-n)
  have hp : 1 ≤ a := by
    have h : (0:ℕ) < n.divisors.card := card_pos.mpr ⟨1,Nat.mem_divisors.mpr
      ⟨one_dvd _,by have := (mem_Ico.mp hn).1;omega⟩⟩
    unfold a MX53.tau
    exact_mod_cast (show 1 ≤ n.divisors.card from h)
  have hb : 0 ≤ b := by unfold b MX53.tau; positivity
  have ha : 0 ≤ a := by linarith
  have ht : a^2*b ≤ a^3+b^3 := by
    rcases le_total a b with h|h
    · nlinarith [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha h 2) hb,
        show 0 ≤ a^3 by positivity]
    nlinarith [mul_le_mul_of_nonneg_left h (sq_nonneg a),show 0 ≤ b^3 by positivity]
  have hc : a^2 ≤ a^3+b^3 := by
    nlinarith [mul_le_mul_of_nonneg_left hp (sq_nonneg a),show 0 ≤ b^3 by positivity]
  apply (mul_le_mul_of_nonneg_left (unitprice hn hs) (sq_nonneg _)).trans
  change a^2*(b+_) ≤ _*(a^3+b^3)
  linarith [mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ 2*(1+log X)^2)]

theorem load_bound (Y D : ℕ) (hs : Q ⊆ Icc 1 X) :
    load77 Y D X Q ≤ (1+2*(1+log X)^2)* ∑ n ∈ leak Y D X, burden X n := by
  rw [load77,mul_sum]
  exact sum_le_sum fun _ h => dualprice (mem_filter.mp h).1 hs

theorem tail_table (A : ℝ) : ∀ᶠ H : ℕ in atTop, ∀ {X : ℕ} {Q : Finset ℕ}, H ≤ X →
    X < 2*H → Q ⊆ Icc 1 X → load77 (y0 H) (d0 H) X Q ≤ H / logScale H^A := by
  filter_upwards [MX76.environs 0,negligible (A+4)] with H e h
  intro X Q hl hu hs
  have hm := h X hl hu
  have ho : MX76.U H 1 0 0 := ⟨e.room,zero_le_one,by simp⟩
  have ht := e.c (by norm_num : (0:ℝ) ≤ 2) MX76.twoG
  have ha := ho.add (ht.mul ((e.logplus hu).npow 2)) e.two
    (by norm_num) (by norm_num : (0:ℝ) ≤ 3) (by norm_num [MX76.slack76])
  have hf := ((ha.mul hm).relax (by norm_num : (0:ℝ)+1=1)
    (by norm_num [MX76.slack76];linarith :
      (3:ℝ)+MX76.slack76 + -(A+4) ≤ -A)).le
  rw [Real.rpow_one,Real.rpow_neg e.room.pos.le,←div_eq_mul_inv] at hf
  exact (load_bound _ _ hs).trans hf
end MX77
