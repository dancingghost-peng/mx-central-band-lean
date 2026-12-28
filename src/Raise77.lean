import Corner77
import Box77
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

open MX74 (support floorSide Sieve Window chargeTag fee fee_le stepD rotate)


theorem rows (H X t d p : ℕ) (e : Ax) :
    (stepD H X t d p e:ℂ) = rect (I H X t e) (J H X t e) X d p (Labels.lower H) t := by
  have he : (stepD H X t d p e:ℂ) = ∑ x ∈ keep H X t e, MX74.row X d p x.prod := by
    simp only [stepD,D,Complex.ofReal_sub,Complex.ofReal_sum,Complex.ofReal_div,
      Complex.ofReal_natCast,MX74.row,sum_sub_distrib,sum_div]
  rw [he]
  exact cols_sum (MX74.row X d p) H X t e

theorem block (ht : t ≤ H/2) (hb : 4 ≤ H) (h : Fit H B e) (X : ℕ) :
    Box H (m0 e) (4*n0 e) (I H X t e) (J H X t e) := by
  obtain ⟨hp,hq,ha,_,_⟩ := h
  obtain ⟨h1,h2⟩ := cols ht X e
  obtain ⟨h3,h4⟩ := sides H X t e
  refine ⟨by omega,by omega,?_,h3,by rw [show 2*(4*n0 e)=8*n0 e by omega];exact h4,h1,h2⟩
  have he : 12 ≤ H^2 := le_trans (by decide : 12 ≤ 4^2) (Nat.pow_le_pow_left hb 2)
  rw [show 6*m0 e*(4*n0 e) = 24*(m0 e*n0 e) by ring,show H^3 = H^2*H by ring]
  exact le_trans (by omega : 24*(m0 e*n0 e) ≤ 12*H) (Nat.mul_le_mul_right _ he)

theorem local_raise (W : Weil42) (a : MX53.Room H) (hs : MX50.Divs H)
    (hb : 4 ≤ H) (ht : t ≤ H/2)
    (hl : (H:ℝ)^(46/100:ℝ) ≤ d) (hd : d ≤ H) (hm : (d:ℝ) ≤ floorSide H B)
    (hr : 0 < r) (hu : (r:ℝ) ≤ (H:ℝ)^(19/1000:ℝ))
    (hp : Sieve X d r P) (hc : X.Coprime d) (he : e ∈ centralTags H B) :
    (∑ p ∈ P, |stepD H X t d p e|) ≤ chargeTag H d r B := by
  by_cases g : (keep H X t e).Nonempty
  · obtain ⟨x,hx⟩ := g
    obtain ⟨σ,hσ⟩ := fits he ht hx
    let f := oriented e σ
    have heq (p : ℕ) : |stepD H X t d p e| =
        ‖rect (I H X t f) (J H X t f) X d p (Labels.lower H) t‖ := by
      rw [←rows,Complex.norm_real,Real.norm_eq_abs,stepD,rotate H X t (d*p) e σ,
        rotate H X t d e σ,stepD]
    simp_rw [heq]
    have h1 := hσ.side1
    have h2 := hσ.side2
    have win : Window H (m0 f) (4*n0 f) d r :=
      ⟨hl,hd,Nat.cast_le.mp (hm.trans h1),Nat.cast_le.mp (hm.trans h2),hr,hu⟩
    apply (rectBound W a hs (block ht hb hσ X) win hp hc _ _).trans
    have hmn : m0 f*(4*n0 f) ≤ 2*H := by
      have hi : m0 f*n0 f ≤ H/2 := hσ.area
      rw [show m0 f*(4*n0 f) = 4*(m0 f*n0 f) by ring];omega
    apply (mul_le_mul_of_nonneg_left (fee_le h1 h2 hmn d r) (sq_nonneg MX53.B)).trans
    unfold chargeTag MX74.gap
    rw [mul_assoc (2:ℝ)]
    exact le_mul_of_one_le_left (by positivity) (by norm_num)
  have he' := not_nonempty_iff_eq_empty.mp g
  simp only [stepD,D,he',sum_empty,zero_div,sub_zero,abs_zero,sum_const_zero]
  unfold chargeTag MX74.gap; positivity

end MX77
