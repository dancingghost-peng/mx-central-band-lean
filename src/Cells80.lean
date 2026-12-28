import Cost80
open Finset Filter
noncomputable section
namespace MX80
open MX Real MX79
open ArithmeticFunction
open MX53 (tau tn)
open MX76 (U Env slack76 environs)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
variable {H X M N m n p q r g t a b l u i j d : ℕ}
variable {P Q S : Finset ℕ} {G A B : ℝ} {c f : ℕ → ℝ}

def block (H X M N b q d : ℕ) := MX79.restrict X N b q d
  (fun p r => weight H M (pulse X q d p r))

theorem transpose (H X M N b q d : ℕ) :
    traceRow H X M N b q d - block H X M N b q d =
      MX79.restrict X N b q d (fun p r => weight H M (loss X q d p r)) := by
  simp only [block,traceRow,fluct,MX79.restrict,mul_sum]
  rw [sum_comm,←sum_sub_distrib]
  apply sum_congr rfl
  intro p _
  rw [sum_comm,←sum_sub_distrib]
  apply sum_congr rfl
  intro r _
  by_cases he : p=r
  · simp [he]
  simp only [if_neg he,weight,loss,mul_sub,sum_sub_distrib]

theorem p_unit (hp : p ∈ usable X q N b) : p.Coprime q := by
  rw [usable_eq] at hp
  exact (mem_filter.mp hp).2

theorem count_use (w : Window H X M N (PrimeBand N b) Q) (q : ℕ) :
    ((usable X q N b).card:ℝ) ≤ 2*N :=
  (Nat.cast_le.mpr (card_le_card (filter_subset _ _))).trans w.num

theorem cell_cost (w : Window H X (pad M) N (PrimeBand N b) Q)
    (ha : q ∈ Q) (hb : d ∈ Q) :
    |traceRow H X M N b q d - block H X M N b q d| ≤ (2*(N:ℝ))^2*fee q d := by
  have hq : 0<q := (mem_Icc.mp (w.qs ha)).1
  have hd : 0<d := (mem_Icc.mp (w.qs hb)).1
  rw [transpose,MX79.restrict]
  apply (abs_sum_le_sum_abs ..).trans
  apply le_trans (b:=∑ _p ∈ usable X q N b, ∑ _r ∈ usable X d N b, fee q d)
  · apply sum_le_sum
    intro p hp
    apply (abs_sum_le_sum_abs ..).trans
    apply sum_le_sum
    intro r hr
    split
    · rw [abs_zero];exact fee_pos .. 
    exact loss_weight hq hd (w.cp q ha) (w.cp d hb) (p_unit hp) (p_unit hr) H M
  rw [sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,←mul_assoc,sq]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul (count_use w q) (count_use w d) (by positivity) (by positivity)) (fee_pos ..)

def project (H X M N b : ℕ) (Q : Finset ℕ) (c : ℕ → ℝ) :=
  ∑ q ∈ Q, ∑ d ∈ Q, if ((q.gcd d:ℕ):ℝ) ≤ gate H then
    c q*c d*block H X M N b q d else 0

theorem aggregate (w : Window H X (pad M) N (PrimeBand N b) Q)
    (hc : ∀ q ∈ Q, |c q| ≤ 1) :
    |remainder H X M N b Q c - project H X M N b Q c| ≤
      (2*(N:ℝ))^2 * (∑ q ∈ Q, ∑ d ∈ Q, fee q d) := by
  rw [remainder,project,←sum_sub_distrib,mul_sum]
  apply (abs_sum_le_sum_abs ..).trans
  apply sum_le_sum
  intro q hq
  rw [←sum_sub_distrib,mul_sum]
  apply (abs_sum_le_sum_abs ..).trans
  apply sum_le_sum
  intro d hd
  split
  · rw [←mul_sub,abs_mul,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _)
      (mul_le_one₀ (hc q hq) (abs_nonneg _) (hc d hd))).trans (cell_cost w hq hd)
  rw [sub_self,abs_zero]
  exact mul_nonneg (sq_nonneg _) (fee_pos ..)

end MX80

