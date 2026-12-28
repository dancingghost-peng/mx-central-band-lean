import Count81
import Amplitude81
open Finset Filter
noncomputable section
namespace MX81
open MX Real MX79
open MX80
open scoped FourierTransform ComplexConjugate
open MX53 (tau tn)
open MX76 (Env slack76 environs)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
variable {H X M N m n p q r g t a b k s w v l u i j d : ℕ}
variable {P Q S : Finset ℕ} {G A B U : ℝ} {c f : ℕ → ℝ}

def zeroBill (H N : ℕ) (B U : ℝ) := 32 * (N:ℝ)^2 * U * unitCost H N B ^2

theorem interaction_le (T : MX18.Test) (X q d : ℕ) (z : Trip × Trip) :
    |interaction T X q d z| ≤ ‖coeff T X q d z.1‖ * ‖coeff T X q d z.2‖ := by
  apply (Complex.abs_re_le_norm _).trans
  rw [norm_mul,Complex.norm_conj]

theorem zero_one (h : Stage H B) (w : Chart H X t M N b Q f) (hm : 0<M)
    (ha : q ∈ box H B) (hb : d ∈ box H B) (hg : (q.gcd d:ℝ) ≤ gate H)
    (hh : Mass H) (hu : 0 ≤ U) (hv : U < (N:ℝ)^2) (S : Finset ℕ) :
    |MX81.diag (MX79.test H M hm) X N b q d S U| ≤ zeroBill H N B U := by
  apply (abs_sum_le_sum_abs ..).trans
  apply le_trans (b:=∑ _z ∈ zeros X N b q d S U, unitCost H N B^2)
  · refine sum_le_sum fun z _ => ?_
    apply (interaction_le ..).trans
    rw [sq]
    exact mul_le_mul (cost h w hm ha hb hg hh _) (cost h w hm ha hb hg hh _)
      (norm_nonneg _) (pos_cost h N)
  rw [sum_const,nsmul_eq_mul,zeroBill]
  exact mul_le_mul_of_nonneg_right (zero_count w hu hv q d S) (sq_nonneg _)

def charge (H : ℕ) (B : ℝ) (F : ℕ → ℕ → ℝ) :=
  ∑ z ∈ box H B ×ˢ box H B, if (z.1.gcd z.2:ℝ) ≤ gate H then F z.1 z.2 else 0

theorem zero_all (h : Stage H B) (w : Chart H X t M N b Q f) (hm : 0<M)
    (hh : Mass H) (hu : 0 ≤ U) (hv : U < (N:ℝ)^2) (S : Finset ℕ) :
    |charge H B (fun q d => MX81.diag (MX79.test H M hm) X N b q d S U)| ≤
      (H:ℝ)*V H B^2 * zeroBill H N B U := by
  have hp : 0 ≤ zeroBill H N B U := by unfold zeroBill;positivity
  apply (abs_sum_le_sum_abs ..).trans
  apply le_trans (b:=∑ _z ∈ box H B ×ˢ box H B, zeroBill H N B U)
  · apply sum_le_sum
    intro z hz
    obtain ⟨ha,hb⟩ := mem_product.mp hz
    split
    next hg => exact zero_one h w hm ha hb hg hh hu hv S
    rwa [abs_zero]
  rw [sum_const,nsmul_eq_mul,card_product,Nat.cast_mul,←sq]
  exact mul_le_mul_of_nonneg_right (box_count h) hp

end MX81

