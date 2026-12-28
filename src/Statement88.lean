import Joint88
open Finset Filter Real
noncomputable section
namespace MX88
open MX MX19 MX48 MX19.Estimate.Spec
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 4600000
set_option maxRecDepth 22000
variable {H X t n q r i u : ℕ} {B : ℝ}
variable {a x : Vec r}


open scoped Topology
/-- The divisor-convolution discrepancy at the actual prefix, including 1/r. -/
def term (H X t r : ℕ) (Q : Finset ℕ) :=
  (∑ q ∈ Q, |MX86.test H X t q (MX48.F (cut H)^r)|) / (r:ℝ)
def paper (H X t : ℕ) (Q : Finset ℕ) :=
  term H X t 5 Q + term H X t 6 Q + term H X t 7 Q

theorem paper_eq (H X t : ℕ) (Q : Finset ℕ) : MX86.last H X t Q = paper H X t Q := by
  unfold MX86.last cost paper term
  simp only [sum_div, Nat.cast_ofNat]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (sum_congr rfl fun q _ => ?_)
    (sum_congr rfl fun q _ => ?_)) (sum_congr rfl fun q _ => ?_)
  · have h : early (MX55.fixed H) X t 8 q = (MX86.test H X t q (MX48.F (cut H)^5))/5 := by
      simp only [MX86.test,early,atN,MX48.line,power,AddMonoidHom.coe_mk,ZeroHom.coe_mk,sum_div]
      apply sum_congr rfl
      intro i _
      norm_num [large]
      split <;> ring
    rw [h,abs_div,abs_of_pos (by norm_num : (0:ℝ)<5)]
  · have h : early (MX55.fixed H) X t 9 q = -(MX86.test H X t q (MX48.F (cut H)^6))/6 := by
      simp only [MX86.test,early,atN,MX48.line,power,AddMonoidHom.coe_mk,ZeroHom.coe_mk,sum_div,←sum_neg_distrib]
      apply sum_congr rfl
      intro i _
      norm_num [large]
      split <;> ring
    rw [h,abs_div,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<6)]
  · have h : early (MX55.fixed H) X t 10 q = (MX86.test H X t q (MX48.F (cut H)^7))/7 := by
      simp only [MX86.test,early,atN,MX48.line,power,AddMonoidHom.coe_mk,ZeroHom.coe_mk,sum_div]
      apply sum_congr rfl
      intro i _
      norm_num [large]
      split <;> ring
    rw [h,abs_div,abs_of_pos (by norm_num : (0:ℝ)<7)]

theorem paper_le (hx : H ≤ X) (hu : X < 2*H) (ht : t ≤ H/2)
    {Q : Finset ℕ} (hq : Q ⊆ moduli H X B) :
    paper H X t Q ≤ E567 B H := by
  rw [←paper_eq]
  have more (i : ℕ) : cost (MX55.fixed H) X t Q i ≤ cost (MX55.fixed H) X t (moduli H X B) i :=
    sum_le_sum_of_subset_of_nonneg hq fun _ _ _ => abs_nonneg _
  exact (add_le_add (add_le_add (more 8) (more 9)) (more 10)).trans (ele hx hu ht)

theorem statement (L : Foundations43) (A : MX86.RootInput) (R : References42)
    (ls : MX54.LS) (sw : MX79.SW) (bt : MX87.Brun87) (B : ℝ) :
    ∀ᶠ H : ℕ in atTop, ∀ X, H ≤ X → X < 2*H → ∀ t, t ≤ H/2 →
      ∀ Q ⊆ moduli H X B, paper H X t Q ≤ C B * H / logScale H ^ (5/2:ℝ) := by
  filter_upwards [max_bound L A R ls sw bt B] with H h
  intro X hx hu t ht Q hq
  exact (paper_le hx hu ht hq).trans h

end MX88
#print axioms MX88.statement
