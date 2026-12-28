import Table23
import Window48
open Finset Filter
noncomputable section
namespace MX49
open MX MX19 MX18 MX48
open scoped Classical ContDiff
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000

def frequencies (U : ℕ) := Icc (-(U:ℤ)) (U:ℤ)
def plane (U : ℕ) := (frequencies U).erase 0 ×ˢ (frequencies U).erase 0
def Δ (j v : ℕ) (x : ℤ × ℤ) := x.1*v-x.2*j
def label (j v : ℕ) (x : ℤ × ℤ) : ℤ × ℕ :=
  (if Δ j v x < 0 then 1 else -1,Nat.log 2 (Δ j v x).natAbs)
def tags (U j v : ℕ) := (plane U).image (label j v)
def shell (U j v : ℕ) (e : ℤ × ℕ) := (plane U).filter (fun x => label j v x = e)
theorem freq_out (U : ℕ) (i : ℤ) (hi : i ∉ frequencies U) : (U:ℝ) ≤ |(i:ℝ)| := by
  rw [frequencies,mem_Icc] at hi
  exact_mod_cast (show (U:ℤ) ≤ |i| by have := le_abs_self i; have := neg_le_abs i; omega)
theorem in_plane {U : ℕ} {x : ℤ × ℤ} (h : x ∈ plane U) :
    0 < x.1.natAbs ∧ x.1.natAbs ≤ U ∧ 0 < x.2.natAbs ∧ x.2.natAbs ≤ U := by
  simp only [plane,mem_product,mem_erase,frequencies,mem_Icc] at h
  omega
variable {C : Finset Four} {Q : Finset ℕ}
def chunk (h : Cover C Q) (p : Test) (X R : ℕ) (n k : MX48.Scale) (r : ℤ)
    (j v : ℕ) (G : Finset (ℤ × ℤ)) :=
  ∑ l ∈ k.span, if l.Coprime r.natAbs then (k.val l:ℂ) *
    ∑ x ∈ G, cross23 h p X R n.span n.val r l j v x.1 x.2 else 0
theorem blocked (h : Cover C Q) (p : Test) (X R : ℕ) (n k : MX48.Scale) (r : ℤ)
    (j v : ℕ) (G : Finset (ℤ × ℤ)) (he : ¬r ∣ (j:ℤ)-v) :
    chunk h p X R n k r j v G = 0 := by
  apply sum_eq_zero
  intro l _
  split
  · rename_i hc
    simp only [barred23 h p X R n.span n.val r l j v _ _ hc he,sum_const_zero,mul_zero]
  · rfl

theorem fiber_sum (h : Cover C Q) (p : Test) (X R : ℕ) (n k : MX48.Scale) (r : ℤ)
    (j v U : ℕ) :
    (∑ e ∈ tags U j v, chunk h p X R n k r j v (shell U j v e)) =
    chunk h p X R n k r j v (plane U) := by
  unfold chunk
  rw [sum_comm]
  apply sum_congr rfl
  intro l _
  split
  · rw [← mul_sum]
    congr 1
    exact sum_fiberwise_of_maps_to (fun x hx => mem_image_of_mem (label j v) hx) (fun x => cross23 h p X R n.span n.val r l j v x.1 x.2)
  · simp

def weight49 (n k : MX48.Scale) (t : Node) :=
  n.val t.2.1 * (if t.2.2.Coprime t.1.natAbs then k.val t.2.2 else 0)
theorem real_square (h : Cover C Q) (p : Test) (X R : ℕ) (n k : MX48.Scale) (U : ℕ)
    (rs : Finset ℤ) :
    ((∑ t ∈ rs ×ˢ n.span ×ˢ k.span, weight49 n k t *
      ‖truncated h p X R t (frequencies U)‖^2 : ℝ):ℂ) =
    ∑ r ∈ rs, ∑ j ∈ shortAxis C, ∑ v ∈ shortAxis C,
      ∑ e ∈ tags U j v, chunk h p X R n k r j v (shell U j v e) := by
  rw [sum_product,Complex.ofReal_sum]
  apply sum_congr rfl
  intro r _
  simp only [fiber_sum]
  simp only [chunk,plane,sum_product]
  rw [sum_comm,Complex.ofReal_sum,sum_comm (s:=shortAxis C)]
  conv_rhs =>
    enter [2,v]
    rw [sum_comm]
  rw [sum_comm (s:=shortAxis C)]
  apply sum_congr rfl
  intro l _
  by_cases hc : l.Coprime r.natAbs
  · simp only [weight49,if_pos hc]
    rw [show (∑ z ∈ n.span, n.val z * k.val l *
        ‖truncated h p X R (r,z,l) (frequencies U)‖^2) = k.val l *
        ∑ z ∈ n.span, n.val z * ‖truncated h p X R (r,z,l) (frequencies U)‖^2 by
          simp only [mul_sum]; exact sum_congr rfl fun _ _ => by ring,
        Complex.ofReal_mul,square23]
    simp only [mul_sum]
    conv_rhs => rw [sum_comm]
    apply sum_congr rfl
    intro j _
    rw [sum_comm]
  · simp [weight49,hc]
end MX49
