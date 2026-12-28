import Drift83
open Finset Filter
noncomputable section
namespace MX83
open MX Real MX79
open MX80 MX81 MX82
open MeasureTheory
open scoped FourierTransform ComplexConjugate
open MX53 (tau tn)
open MX76 (Env slack76 environs)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
variable {H X M N m n p q r g t a b k s w v l u i j d : ℕ}
variable {P Q S : Finset ℕ} {G A B U : ℝ} {c f : ℕ → ℝ}

open MX48 (moduli bands band)
def left83 (H X t j q : ℕ) : ℝ :=
  if j=3 then |MX72.signed H X t q (MX78.stayed H t)| else MX65.charge H X t j q

theorem per_tag (B : ℝ) (H X t j q : ℕ) :
    |MX77.leftWide B H X t j q - left83 H X t j q| ≤
    |MX72.signed H X t q (MX78.outside H)-MX72.signed H X t q (MX78.stayed H t)| := by
  rw [MX77.leftWide,left83]
  split
  · exact abs_abs_sub_abs_le _ _
  · rw [sub_self,abs_zero]
    exact abs_nonneg _

theorem signed_tags (B : ℝ) (H X t j : ℕ) (Q : Finset ℕ) (a : ℕ → ℝ)
    (ha : ∀ q∈Q, |a q| ≤ 1) :
    |∑ q∈Q, a q * (MX77.leftWide B H X t j q - left83 H X t j q)| ≤ drift H X t Q := by
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro q hq
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (ha q hq)).trans (per_tag B H X t j q)

theorem mixed (H X t : ℕ) (Q : Finset ℕ) (a : ℕ → ℝ)
    (ha : ∀ q∈Q, |a q| ≤ 1) :
    |∑ q∈Q, a q * (MX72.signed H X t q (MX78.outside H) -
                   MX72.signed H X t q (MX78.stayed H t))| ≤ drift H X t Q := by
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro q hq
  rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (ha q hq)

theorem price83 (e : Env H B) :
    (H:ℝ)/logScale H^(9/4:ℝ) ≤ MX76.quota H B := by
  have hp := e.room.pos
  apply MX76.price_quota e
  refine ⟨e.room,by positivity,?_⟩
  rw [Real.rpow_one,show (-9/4:ℝ) = -(9/4) by ring,Real.rpow_neg hp.le,←div_eq_mul_inv]

theorem compare83 (B : ℝ) (sw : SW) (abl : Analytic83) :
    ∀ᶠ H : ℕ in atTop, ∀ {X t : ℕ}, H ≤ X → X < 2*H → t ≤ H/2 →
    ∀ (j : ℕ) (Q : Finset ℕ), Q ⊆ moduli H X B →
      |(∑ q∈Q, MX77.leftWide B H X t j q) - ∑ q∈Q, left83 H X t j q| ≤
      2 * MX76.quota H B := by
  filter_upwards [environs B,drift83 B sw abl] with H e hd
  intro X t hx hu ht j Q hq
  have hs := signed_tags B H X t j Q (fun _ => 1) (fun _ _ => by norm_num)
  simp only [one_mul,sum_sub_distrib] at hs
  exact hs.trans ((hd hx hu hq ht).trans (mul_le_mul_of_nonneg_left (price83 e) (by norm_num)))

end MX83

