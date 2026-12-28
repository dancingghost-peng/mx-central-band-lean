import Rescale82
open Finset Filter
noncomputable section
namespace MX82
open MX Real MX79
open MX80 MX81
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

variable {z : Block} {i : Site}
def inner82 (X : ℕ) (z : Block) (a : Key) :=
  ∑' i : Site, (smooth z i:ℂ) * twist X i a

theorem spin_restrict {a : Key} (ha : twist X i a ≠ 0) :
    i.1.Coprime i.2 := by
  unfold twist at ha
  split at ha
  next h => exact (h.of_dvd_left (dvd_mul_left ..)).of_dvd_right (dvd_mul_left ..)
  contradiction

theorem inner_exact (h : Stage H B) (hm : margin H B) (hz : z∈inputs H B)
    (X : ℕ) (a : Key) : inner82 X z a =
      ∑ i ∈ units H B z.1, (smooth z i:ℂ)*twist X i a := by
  apply tsum_eq_sum
  intro i hi
  obtain ⟨hg,_,ha,hb⟩ := input_spec h hm hz
  by_contra he
  have hu := spin_restrict (show twist X i a ≠ 0 from right_ne_zero_of_mul he)
  have he' := Complex.ofReal_ne_zero.mp (left_ne_zero_of_mul he)
  unfold smooth at he'
  have hr := support_axis hg ha.1 ha.2.2.1 (left_ne_zero_of_mul he')
  have ht := support_axis hg hb.1 hb.2.2.1 (right_ne_zero_of_mul he')
  exact hi (mem_filter.mpr ⟨mem_product.mpr ⟨hr.1,ht.1⟩,mem_product.mpr ⟨hr.2,ht.2⟩,hu⟩)

theorem pack (h : Stage H B) (hm : margin H B) (hz : z∈inputs H B)
    (X : ℕ) (K : Finset Key) (F : Key → ℂ) :
    (∑ i ∈ units H B z.1,
      smooth z i * (∑ a ∈ K, F a * twist X i a).re) =
    (∑ a ∈ K, F a * inner82 X z a).re := by
  simp only [inner_exact h hm hz,mul_sum,Complex.re_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro i _
  have aux (u : ℝ) (v : ℂ) : u * v.re = ((u:ℂ)*v).re := by simp [Complex.mul_re]
  rw [aux,mul_left_comm]

end MX82

