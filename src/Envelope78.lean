import Interface78
import Main78
open Finset Filter
noncomputable section
namespace MX78
open MX MX19 MX19.Estimate MX19.Estimate.Spec
open MX48 (tile low high Ax oriented Perm moduli bands band)
open MX55 (active55 size)
open MX72 (keep Central)
open Real
open scoped FourierTransform Classical ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 20000
variable {H d X M N k j D p r t n m l u q v Y R Z w y z W : ℕ}
variable {e : Ax} {x : Four} {B : ℝ} {P Q : Finset ℕ}
open MX77 (m0 n0 J bigAt colsAt freeCost y0 d0 breadth admissible)
open MX48 (cut rough)
variable {A : Finset Four} {a b : Four}

def allBills (H X t : ℕ) (Q : Finset ℕ) :=
  insert (0:ℝ) (((flying H t) ×ˢ (keys H X (K78 H))).image (fun z =>
    ∑ q ∈ Q, |standard H X t q (face H t z.1) (K78 H) z.2|))
def worst (H X t : ℕ) (Q : Finset ℕ) :=
  (allBills H X t Q).max' ⟨0,mem_insert_self ..⟩
theorem witness_max (h : MX53.Room H) (ht : t ≤ H/2) (X : ℕ) (Q : Finset ℕ) :
    worst H X t Q = 0 ∨
    ∃ (a b : ℕ) (f : ℕ → ℝ), y0 H < a ∧ a ≤ b ∧ b ≤ 2*a ∧ (b:ℝ) ≤ cut H ∧
      CoeffWindow H X t f ((Icc a b).filter Nat.Prime) ∧
      worst H X t Q = ∑ q ∈ Q, |∑ m ∈ Icc 1 t, f m *
          ∑ p ∈ (Icc a b).filter Nat.Prime, residue X q (m*p)| := by
  have hs : worst H X t Q ∈ allBills H X t Q := max'_mem .. 
  rcases mem_insert.mp hs with he|he
  · exact .inl he
  obtain ⟨⟨e,i⟩,he,heq⟩ := mem_image.mp he
  obtain ⟨a,b,hl,hu,hb,hc,hf,hp⟩ := actual_window h ht (mem_product.mp he).2 (face H t e)
  right
  refine ⟨a,b,_,hl,hu,hb,hc,hf,?_⟩
  rw [←heq]
  exact sum_congr rfl fun q _ => congrArg abs (hp q)

theorem weigh (h : MX53.Room H) (X t : ℕ) (Q : Finset ℕ) :
    (∑ q ∈ Q, |combine H X t q (fun e i q' => standard H X t q' e (K78 H) i)|) ≤
      logScale H ^ (144:ℝ) * worst H X t Q := by
  have hp := h.pos
  have he : ((flying H t).card:ℝ) ≤ logScale H^(8:ℝ) := by
    rw [show (8:ℝ)=(↑(8:ℕ):ℝ) by norm_num, Real.rpow_natCast]
    exact (Nat.cast_le.mpr (card_le_card (fly_sub H t))).trans (MX55.tag_bound h)
  apply le_trans (b:=∑ q ∈ Q, ∑ e ∈ flying H t, ∑ i ∈ keys H X (K78 H), |standard H X t q (face H t e) (K78 H) i|)
  · apply sum_le_sum
    intro q _
    rw [combine,abs_mul]
    apply (mul_le_of_le_one_left (abs_nonneg _) (by norm_num : |(1:ℝ)/4|≤1)).trans
    exact (abs_sum_le_sum_abs ..).trans (sum_le_sum (fun _ _ => abs_sum_le_sum_abs ..))
  rw [sum_comm]


  apply le_trans (b:=∑ _e ∈ flying H t, ∑ _i ∈ keys H X (K78 H), worst H X t Q)
  · apply sum_le_sum
    intro e ha
    rw [sum_comm]
    apply sum_le_sum
    intro i hi
    apply le_max'
    exact mem_insert_of_mem (mem_image.mpr ⟨(e,i),mem_product.mpr ⟨ha,hi⟩,rfl⟩)
  rw [sum_const,nsmul_eq_mul,sum_const,nsmul_eq_mul,←mul_assoc,
    show (144:ℝ)=8+136 by norm_num,Real.rpow_add hp]
  have hi : 0 ≤ worst H X t Q := le_max' _ _ (mem_insert_self ..)
  exact mul_le_mul_of_nonneg_right (mul_le_mul he (grid_size h X).2 (Nat.cast_nonneg _) (by positivity)) hi

theorem transport (B : ℝ) : ∀ᶠ H : ℕ in atTop, ∀ {X t : ℕ} {Q : Finset ℕ},
    H ≤ X → X < 2*H → Q ⊆ moduli H X B → t ≤ H/2 →
    (∑ q ∈ Q, |MX72.signed H X t q (outside H) - MX72.signed H X t q (stayed H t)|) ≤
      H/logScale H^(9/4:ℝ) + logScale H^(144:ℝ) * worst H X t Q := by
  filter_upwards [MX53.room53,compare78 B] with H h hv
  intro X t Q hl hu hs ht
  apply le_trans _ (add_le_add (hv hl hu hs ht) (weigh h X t Q))
  rw [←sum_add_distrib]
  apply sum_le_sum
  intro q _
  rw [rect78,←sub_sub]
  exact (le_trans (le_of_eq (congrArg abs
    (sub_add_cancel (MX72.signed H X t q (outside H) - MX72.signed H X t q (stayed H t))
      (combine H X t q (fun e i q' => standard H X t q' e (K78 H) i))).symm)) (abs_add_le ..))
end MX78
