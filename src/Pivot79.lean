import Model79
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

def restrict (X N b q d : ℕ) (K : ℕ → ℕ → ℝ) :=
  ∑ p ∈ usable X q N b, ∑ r ∈ usable X d N b, if p=r then 0 else K p r

def testPair (X m q d p r : ℕ) :=
  residue X q (m*p) * residue X d (m*r)

theorem usable_pair (N b m : ℕ) (hq : X.Coprime q) (hd : X.Coprime d) :
    (∑ p ∈ clean X (PrimeBand N b), ∑ r ∈ clean X (PrimeBand N b),
      if p=r then 0 else testPair X m q d p r) =
      restrict X N b q d (testPair X m q d) := by
  rw [restrict,usable_eq,usable_eq]
  simp only [sum_filter]
  apply sum_congr rfl
  intro p _
  by_cases hp : p.Coprime q
  · rw [if_pos hp]
    apply sum_congr rfl
    intro r _
    by_cases hr : r.Coprime d
    · rw [if_pos hr]
    rw [if_neg hr,testPair,mul_comm m r,MX77.nonunit hd hr,mul_zero,ite_self]
  rw [if_neg hp]
  apply sum_eq_zero
  intro r _
  rw [testPair,mul_comm m p,MX77.nonunit hq hp,zero_mul,ite_self]

theorem flip (S Q : Finset ℕ) (f : ℕ → ℕ → ℕ → ℕ → ℝ) :
    (∑ p ∈ S, ∑ r ∈ S, ∑ q ∈ Q, ∑ d ∈ Q, f p r q d) =
    ∑ q ∈ Q, ∑ d ∈ Q, ∑ p ∈ S, ∑ r ∈ S, f p r q d := by
  have h := sum_comm (s:=S ×ˢ S) (t:=Q ×ˢ Q)
    (f:=fun z y => f z.1 z.2 y.1 y.2)
  simpa only [sum_product] using h

theorem turned (X H N b m : ℕ) (Q : Finset ℕ) (c : ℕ → ℝ)
    (hc : ∀ q ∈ Q, X.Coprime q) :
    off X m (clean X (PrimeBand N b)) Q c (gate H) =
      ∑ q ∈ Q, ∑ d ∈ Q, if ((q.gcd d:ℕ):ℝ) ≤ gate H then
        c q*c d*restrict X N b q d (testPair X m q d) else 0 := by
  let S := clean X (PrimeBand N b)
  let F (p r q d : ℕ) := if ((q.gcd d:ℕ):ℝ) ≤ gate H then
    c q*c d*(if p=r then 0 else testPair X m q d p r) else 0
  apply Eq.trans _ ((flip S Q F).trans ?_)
  · apply sum_congr rfl
    intro p _
    apply sum_congr rfl
    intro r _
    by_cases hp : p=r
    · simp [hp,F]
    rw [if_neg hp,small]
    apply sum_congr rfl
    intro q _
    apply sum_congr rfl
    intro d _
    simp only [F,if_neg hp,testPair,atom]
    split <;> ring
  apply sum_congr rfl
  intro q hq
  apply sum_congr rfl
  intro d hd
  rw [←usable_pair N b m (hc q hq) (hc d hd)]
  unfold F
  by_cases hi : ((q.gcd d:ℕ):ℝ) ≤ gate H
  · simp only [if_pos hi,mul_sum,S]
  simp [hi]

end MX79

