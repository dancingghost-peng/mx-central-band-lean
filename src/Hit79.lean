import Spacing79
open Finset Filter
noncomputable section
namespace MX79
open MX Real
open MX53 (tau tn)
open MX76 (U Env slack76 environs)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 20000
variable {H X M N m n p q r g t a b l u i j d : ℕ}
variable {P Q S : Finset ℕ} {G A B : ℝ} {c f : ℕ → ℝ}

def hit (X m g : ℕ) (P : Finset ℕ) := ∑ p ∈ row X m g P, tau (X-m*p)
theorem lifted (w : Window H X M N P Q) (hm : m ∈ Icc 1 M) (g : ℕ) :
    (∑ p ∈ P, ∑ q ∈ Q.filter (fun q => g ∣ q), |residue X q (m*p)|) ≤
    hit X m g P + P.card * (∑ q ∈ Q.filter (fun q => g ∣ q), 1/(q.totient:ℝ)) := by
  rw [hit,row,sum_filter,←nsmul_eq_mul,←sum_const,←sum_add_distrib]
  apply sum_le_sum
  intro p hp
  have hn := (mem_Ico.mp (w.point hm hp)).2
  apply (sum_le_sum fun q _ => MX76.single_residue hn.le q).trans
  rw [sum_add_distrib,MX76.read_sum]
  apply add_le_add_left
  split
  · exact MX76.reads_tau (by omega) _
  next he =>
    have hh : MX76.reads (Q.filter (fun q => g ∣ q)) (X-m*p) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro q hq
      exact he (dvd_trans (mem_filter.mp (mem_filter.mp hq).1).2 (mem_filter.mp hq).2)
    rw [hh,card_empty,Nat.cast_zero]

theorem tail_hit (w : Window H X M N P Q) (hm : m ∈ Icc 1 M) (hG : 0 ≤ G) (hN : G ≤ N)
    (hs : S ⊆ Icc 1 X) (ha : ∀ g ∈ S, G ≤ g ∧ X.Coprime g) :
    G * (∑ g ∈ S, hit X m g P ^ 2) ≤
      3*(N:ℝ) * ∑ p ∈ P, tau (X-m*p)^3 := by
  apply le_trans (b:= 3*(N:ℝ) * ∑ g ∈ S, ∑ p ∈ row X m g P, tau (X-m*p)^2)
  · rw [mul_sum,mul_sum]
    apply sum_le_sum
    intro g hg
    unfold hit
    apply (mul_le_mul_of_nonneg_left (MX76.step _ _) hG).trans
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right (spacing w hm (ha g hg).2 (mem_Icc.mp (hs hg)).1
      hG (ha g hg).1 hN) (sum_nonneg fun _ _ => sq_nonneg _)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simp only [row,sum_filter]
  rw [sum_comm]
  apply sum_le_sum
  intro p hp
  have hn := (mem_Ico.mp (w.point hm hp)).2
  rw [←sum_filter,sum_const,nsmul_eq_mul,pow_succ (tau _) 2,mul_comm (tau _ ^ 2)]
  exact mul_le_mul_of_nonneg_right (MX76.reads_tau (by omega) S) (sq_nonneg _)

end MX79

