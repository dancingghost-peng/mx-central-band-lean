import Row53
open Finset Filter
noncomputable section
namespace MX53
open MX MX18 MX19 MX19.Estimate MX48 MX49
open scoped FourierTransform ContDiff Classical
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 18000
open Real MX50 MX52A

variable {H X R : ℕ} {Q S : Finset ℕ}
theorem zero_total (s n t : MX48.Scale) (S Q : Finset ℕ)
    (hs : S ⊆ n.span) (hq : Q ⊆ t.span) :
    (∑ _x ∈ S, ∑ q ∈ Q, 5*(s.n:ℝ)/q) ≤ 250*(s.n:ℝ)*n.n := by
  have ha : (S.card:ℝ) ≤ 5*n.n := by exact_mod_cast (card_le_card hs).trans (span_card n)
  have hb : (Q.card:ℝ) ≤ 5*t.n := by exact_mod_cast (card_le_card hq).trans (span_card t)
  have ht : 0 < (t.n:ℝ) := by exact_mod_cast t.pos
  apply le_trans (b:=∑ _x ∈ S, ∑ _q ∈ Q, 10*(s.n:ℝ)/t.n)
  · apply sum_le_sum;intro x _
    apply sum_le_sum;intro q h
    have he := (mem_Icc.mp (hq h)).1
    have hp : 0 < q := by have := t.pos;omega
    have hu : (t.n:ℝ) ≤ 2*q := by exact_mod_cast (by omega : t.n ≤ 2*q)
    rw [div_le_div_iff₀ (by positivity) ht]
    linarith [mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α:=ℝ) s.n)]
  simp only [sum_const,nsmul_eq_mul]
  apply le_trans (b:=(5*n.n:ℝ)*(5*t.n*(10*(s.n:ℝ)/t.n)))
  · gcongr
  exact le_of_eq (by field_simp; ring)

theorem linear_total (s n t : MX48.Scale) (S Q : Finset ℕ)
    (hx : X < 2*H) (hm : s.n*n.n ≤ H)
    (hc : ∀ x ∈ S, 1 < x ∧ x.Coprime X)
    (hs : S ⊆ n.span) (hq : Q ⊆ t.span) :
    ∑ q ∈ Q, ∑ x ∈ S, MX53.unitCost s.span s.n X q x ≤
      3*bowl (25*H) + 250*(H:ℝ) := by
  have ha (a : ℕ) (h : a ∈ s.span) : 0 < a := by
    have := (mem_Icc.mp h).1; have := s.pos;omega
  have hu (x : ℕ) (h : x ∈ S) (a : ℕ) (h' : a ∈ s.span) : x*a ≤ 25*H := by
    apply (Nat.mul_le_mul (mem_Icc.mp (hs h)).2 (mem_Icc.mp h').2).trans
    rw [show 5*n.n*(5*s.n) = 25*(s.n*n.n) by ring]
    exact Nat.mul_le_mul_left _ hm
  rw [sum_comm]
  simp only [MX53.unitCost,sum_add_distrib]
  apply add_le_add
  · apply le_trans _ (rectangle (X:=X) (Y:=25*H) (by omega) ha hc hu Q)
    exact le_of_eq (sum_congr rfl (fun _ _ => sum_comm))
  exact (zero_total s n t S Q hs hq).trans (by
    rw [mul_assoc];exact mul_le_mul_of_nonneg_left (by exact_mod_cast hm) (by norm_num))
end MX53
