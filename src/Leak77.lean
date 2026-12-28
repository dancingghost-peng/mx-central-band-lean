import Tail77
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

open MX76 (smooth cnt count_full moments step)

def leak (Y D X : ℕ) := (Ico 1 X).filter (fun n => ∃ d ∈ smooth Y X, D < d ∧ d ∣ n)
theorem leaks (Y D X : ℕ) : ((leak Y D X).card:ℝ) ≤ X * farSum Y X D := by
  have hs : leak Y D X ⊆ ((smooth Y X).filter fun d => D < d).biUnion
      (fun d => (Icc 1 (X/d)).image (fun i => i*d)) := by
    intro n hn
    obtain ⟨hn,d,hd,hg,h⟩ := mem_filter.mp hn
    obtain ⟨ha,hb⟩ := mem_Ico.mp hn
    have hi : 0<d := (mem_Icc.mp (mem_filter.mp hd).1).1
    exact mem_biUnion.mpr ⟨d,mem_filter.mpr ⟨hd,hg⟩,mem_image.mpr ⟨n/d,
      mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd ha h) hi,
      Nat.div_le_div_right hb.le⟩,Nat.div_mul_cancel h⟩⟩
  apply (Nat.cast_le.mpr ((card_le_card hs).trans card_biUnion_le)).trans
  rw [Nat.cast_sum,farSum,mul_sum]
  apply sum_le_sum
  intro d hd
  apply (Nat.cast_le.mpr card_image_le).trans
  rw [Nat.card_Icc,Nat.add_sub_cancel,mul_one_div]
  exact Nat.cast_div_le

theorem sixth (X : ℕ) (A : Finset ℕ) (ha : A ⊆ Icc 1 X) :
    (∑ n ∈ A, MX53.tau n ^ 6) ≤ X * (MX75.mass X)^63 := by
  have he (n : ℕ) (hn : n ∈ A) : MX53.tau n ^ 6 = cnt X n ^ 6 :=
    congrArg (·^6) (count_full (mem_Icc.mp (ha hn)).2).symm
  rw [sum_congr rfl he]
  exact (sum_le_sum_of_subset_of_nonneg ha (fun _ _ _ => by positivity)).trans (moments X 6 X)

def burden (X n : ℕ) := MX53.tau n ^ 3 + MX53.tau (X-n)^3
theorem burden_bound (Y D X : ℕ) :
    (∑ n ∈ leak Y D X, burden X n)^2 ≤
    (X * farSum Y X D) * (4 * (X * MX75.mass X^63)) := by
  have hs : leak Y D X ⊆ Icc 1 X := fun n hn =>
    let h := mem_Ico.mp (mem_filter.mp hn).1
    mem_Icc.mpr ⟨h.1,h.2.le⟩
  have ht : (leak Y D X).image (fun n => X-n) ⊆ Icc 1 X := by
    intro m hm
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hm
    have h := mem_Ico.mp (mem_filter.mp hn).1
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  have h2 := sixth X _ ht
  rw [sum_image (show Set.InjOn (fun n => X-n) ↑(leak Y D X) from by
    intro n hn m hm he
    have h1 := mem_Icc.mp (hs hn)
    have h2 := mem_Icc.mp (hs hm)
    change X-n = X-m at he
    omega)] at h2
  apply (step _ _).trans
  apply mul_le_mul (leaks Y D X) _ (sum_nonneg fun _ _ => sq_nonneg _)
    ((Nat.cast_nonneg _).trans (leaks Y D X))
  apply le_trans (b:=∑ n ∈ leak Y D X, (2 * MX53.tau n^6 + 2 * MX53.tau (X-n)^6))
  · apply sum_le_sum
    intro n _
    unfold burden
    nlinarith [sq_nonneg (MX53.tau n ^ 3 - MX53.tau (X-n)^3)]
  rw [sum_add_distrib,←mul_sum,←mul_sum]
  linarith [sixth X _ hs]
end MX77
