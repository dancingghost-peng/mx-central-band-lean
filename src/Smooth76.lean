import Endpoint75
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

def pieces (Y m : ℕ) := m.divisors.filter fun d => d ∈ (Y+1).smoothNumbers
def cnt (Y m : ℕ) := ((pieces Y m).card:ℝ)
def smooth (Y N : ℕ) := (Icc 1 N).filter fun d => d ∈ (Y+1).smoothNumbers
theorem cnt_nn (Y m : ℕ) : 0 ≤ cnt Y m := by unfold cnt;positivity

theorem submul (Y m n : ℕ) : cnt Y (m*n) ≤ cnt Y m * cnt Y n := by
  have hs : pieces Y (m*n) ⊆ ((pieces Y m) ×ˢ (pieces Y n)).image (fun x => x.1*x.2) := by
    intro d hd
    obtain ⟨hd,hf⟩ := mem_filter.mp hd
    obtain ⟨hd,hp⟩ := Nat.mem_divisors.mp hd
    obtain ⟨i,j,hi,hj,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hd
    exact mem_image.mpr ⟨(i,j),mem_product.mpr
      ⟨mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hi,left_ne_zero_of_mul hp⟩,
        Nat.mem_smoothNumbers_of_dvd hf (dvd_mul_right _ _)⟩,
       mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hj,right_ne_zero_of_mul hp⟩,
        Nat.mem_smoothNumbers_of_dvd hf (dvd_mul_left _ _)⟩⟩,rfl⟩
  have hu := (card_le_card hs).trans card_image_le
  rw [card_product] at hu
  unfold cnt
  exact_mod_cast hu

theorem reciprocal (Y N : ℕ) :
    (∑ n ∈ smooth Y N, 1/(n:ℝ)) ≤ mass Y := by
  have hf := MX75.sum_rho (le_refl 0) Y
  let F := (smooth Y N).attach
  let g : {n // n ∈ smooth Y N} → (Y+1).smoothNumbers :=
    fun n => ⟨n.1,(mem_filter.mp n.2).2⟩
  have hh := (hf.summable.sum_le_tsum (F.image g) (fun n _ => MX75.rho_nn ..)).trans_eq hf.tsum_eq
  rw [sum_image (show Set.InjOn g ↑F from fun _ _ _ _ h =>
    Subtype.ext (congrArg (fun n : (Y+1).smoothNumbers => (n:ℕ)) h))] at hh
  have he : ∀ n, MX75.rho 0 n = 1/(n:ℝ) := fun n => by simp [MX75.rho,MX75.damp]
  have hv : (∑ x ∈ F, MX75.rho 0 (g x)) = ∑ x ∈ smooth Y N, 1/(x:ℝ) := by
    rw [←Finset.sum_attach (smooth Y N) (fun n => 1/(n:ℝ))]
    exact sum_congr rfl fun x _ => he _
  rw [hv] at hh
  simp only [he] at hh
  exact hh

theorem within (hm : m ∈ Icc 1 N) (hd : d ∈ pieces Y m) :
    d ∈ smooth Y N ∧ m/d ∈ Icc 1 (N/d) ∧ d*(m/d) = m := by
  obtain ⟨hp,hu⟩ := mem_Icc.mp hm
  obtain ⟨hc,hs⟩ := mem_filter.mp hd
  have hv := Nat.dvd_of_mem_divisors hc
  have hh := Nat.le_of_dvd hp hv
  have hn := Nat.pos_of_dvd_of_pos hv hp
  exact ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hn,hh.trans hu⟩,hs⟩,
    mem_Icc.mpr ⟨Nat.div_pos hh hn,Nat.div_le_div_right hu⟩,Nat.mul_div_cancel' hv⟩

end MX76
