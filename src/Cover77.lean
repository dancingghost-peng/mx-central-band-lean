import Pool77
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

open MX76 (reads bill bad residual V quotient_range pick unmarked reads_tau clearQ damage read_sum single_residue)
open MX75 (chosen)
open MX72 (switched pass)
theorem marked (hx : H ≤ X) (hu : X < 2*H) (ht : t ≤ H/2) (hl : 0 < l)
    (hy : Y ≤ y) (hw : w ≤ Z) (hW : W ≤ Z)
    (hq : Q ⊆ Icc l u) (ha : ∀ q ∈ Q, residual Y Z q)
    (he : x ∈ pool H X t B) (hn : ¬ bad Y (X-x.prod))
    (hf : ¬ pass (chosen X y W) (X-x.prod)) :
    reads Q (X-x.prod) ⊆ switched (chosen X Y w) Q (V H X l u y Z) (X-x.prod) := by
  intro q h
  obtain ⟨hg,hd⟩ := mem_filter.mp h
  obtain ⟨_,hb,hc⟩ := pool_mem he
  have hm : 0 < X-x.prod := by omega
  have hp := (Nat.coprime_self_sub_right (by omega : x.prod ≤ X)).mpr hc.symm
  obtain ⟨h1,h2⟩ := unmarked (X:=X) hw (ha q hg) hd hn
  have hh : X.Coprime ((X-x.prod)/q) :=
    hp.of_dvd_right ⟨q,(Nat.div_mul_cancel hd).symm⟩
  exact mem_filter.mpr ⟨hg,hd,mem_filter.mpr ⟨quotient_range hm (by omega) (by omega)
    hl (hq hg) hd,hh,pick hy hW h1 hd hn hf⟩,h2⟩

theorem pointwise (hx : H ≤ X) (hu : X < 2*H) (ht : t ≤ H/2) (hl : 0 < l)
    (hy : Y ≤ y) (hw : w ≤ Z) (hW : W ≤ Z)
    (hq : Q ⊆ Icc l u) (ha : ∀ q ∈ Q, residual Y Z q)
    (he : x ∈ pool H X t B) :
    ((reads Q (X-x.prod)).card:ℝ) ≤
      (if bad Y (X-x.prod) then MX53.tau (X-x.prod) else 0) +
      ((switched (chosen X Y w) Q (V H X l u y Z) (X-x.prod)).card:ℝ) +
      (if pass (chosen X y W) (X-x.prod) then
        ((reads (clearQ Y Z Q) (X-x.prod)).card:ℝ) else 0) := by
  by_cases hb : bad Y (X-x.prod)
  · rw [if_pos hb]
    have hm : 0 < X-x.prod := by
      have := (pool_mem he).2.1
      omega
    apply (reads_tau hm Q).trans
    apply le_add_of_le_of_nonneg (le_add_of_nonneg_right (Nat.cast_nonneg _))
    split <;> positivity
  rw [if_neg hb,zero_add]
  by_cases hp : pass (chosen X y W) (X-x.prod)
  · rw [if_pos hp]
    apply le_add_of_nonneg_of_le (Nat.cast_nonneg _)
    apply Nat.cast_le.mpr
    apply card_le_card
    intro q h
    obtain ⟨hq',hd⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hq',(unmarked (X:=X) hw (ha q hq') hd hb).1⟩,hd⟩
  rw [if_neg hp,add_zero]
  exact Nat.cast_le.mpr (card_le_card (marked hx hu ht hl hy hw hW hq ha he hb hp))

theorem cover (a : MX53.Room H) (hx : H ≤ X) (hu : X < 2*H) (ht : t ≤ H/2)
    (hl : 0 < l) (hY : 0 < Y) (hy : Y ≤ y) (hw : w ≤ Z) (hW : W ≤ Z)
    (hq : Q ⊆ Icc l u) (ha : ∀ q ∈ Q, residual Y Z q) (B : ℝ) :
    bill (pool H X t B) X Q ≤ damage Y X +
      (∑ e ∈ centralTags H B, MX72.count H X t e (chosen X Y w) Q (V H X l u y Z)) +
      bill (good H X t B (chosen X y W)) X (clearQ Y Z Q) := by
  unfold bill
  apply (sum_le_sum (s:=pool H X t B) fun x he => pointwise hx hu ht hl hy hw hW hq ha he).trans
  rw [sum_add_distrib,sum_add_distrib,←sum_filter (fun x : Four => pass (chosen X y W) (X-x.prod))]
  have h := a.big
  apply add_le_add_left
  apply add_le_add (bad_pool a ht (by omega) hY (by omega) B)
  rw [pool_sum]
  exact le_rfl

def absolute (H X t : ℕ) (B : ℝ) (Q : Finset ℕ) :=
  ∑ q ∈ Q, |MX72.signed H X t q (centralTags H B)|

theorem raw_rows (ht : t < X) (H : ℕ) (B : ℝ) (Q : Finset ℕ) :
    absolute H X t B Q ≤ 1/4 * (bill (pool H X t B) X Q +
      ((pool H X t B).card:ℝ) * (∑ q ∈ Q, 1/(q.totient:ℝ))) := by
  have he (q : ℕ) : MX72.signed H X t q (centralTags H B) =
      -(1:ℝ)/4 * ∑ x ∈ pool H X t B, residue X q x.prod := by
    rw [pool_sum,MX72.signed,mul_sum]
    rfl
  simp only [absolute,he,abs_mul,abs_div,abs_neg,abs_one,
    abs_of_pos (by norm_num : (0:ℝ)<4),←mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply (sum_le_sum fun q _ => (abs_sum_le_sum_abs ..).trans
    (sum_le_sum fun x h => single_residue ((pool_mem h).2.1.trans ht.le) q)).trans
  rw [sum_comm]
  simp only [sum_add_distrib,read_sum,sum_const,nsmul_eq_mul,bill]
  exact le_rfl


end MX77
