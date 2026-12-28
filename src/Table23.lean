import Finish23
open Finset
open MeasureTheory Real FourierTransform
open scoped FourierTransform ContDiff
noncomputable section
namespace MX19
set_option autoImplicit false
set_option maxHeartbeats 2200000
open MX18

open MX
variable {C : Finset Four} {Q : Finset ℕ}

theorem barred23 (h : Cover C Q) (p : Test) (X R : ℕ) (N : Finset ℕ)
    (W : ℕ → ℝ) (r : ℤ) (k j j' : ℕ) (i i' : ℤ)
    (hc : k.Coprime r.natAbs) (hr : ¬ r ∣ (j:ℤ)-j') :
    cross23 h p X R N W r k j j' i i' = 0 := by
  have hk : IsCoprime r (k:ℤ) := hc.isCoprime.symm.of_isCoprime_of_dvd_left Int.dvd_natAbs_self
  apply sum_eq_zero
  intro n _
  rw [gate23,gate23,star_sum,sum_mul]
  apply mul_eq_zero_of_right
  apply sum_eq_zero
  intro q _
  rw [mul_sum]
  apply sum_eq_zero
  intro q' _
  split
  · rename_i ha
    split
    · rename_i hb
      exact False.elim (hr (common_r hk ha.2.1 hb.2.1))
    · simp
  · simp

namespace Track23
variable {b : Strip23} (t : Track23 b)
def det (x : ℤ × ℤ) := x.1*b.v-x.2*t.a.u
def pair (d : ℕ) := (t.i d,t.i' d)

/-- One signed D-bin of the h₁,h₂ plane. Width conditions refer to
coordinates separately. No analytic input. -/
structure Bin (G : Finset (ℤ × ℤ)) : Prop where
  sign : b.sgn = 1 ∨ b.sgn = -1
  cp : t.a.u.Coprime b.v
  range : ∀ x ∈ G, ∀ y ∈ G,
    (x.1-y.1).natAbs < t.a.u ∧ (x.2-y.2).natAbs < b.v
  hit : ∀ d ∈ b.D, t.pair d ∈ G ∧ t.det (t.pair d) = -b.sgn*(d:ℤ)
  covers : ∀ x ∈ G, ∃ d ∈ b.D, t.det x = -b.sgn*(d:ℤ)

variable {t} {G : Finset (ℤ × ℤ)}
theorem Bin.index (g : t.Bin G) (d : ℕ) (hd : d ∈ b.D) :
    b.sgn*(b.X*d:ℕ) = t.signIndex d := by
  change _ = -(b.X:ℤ)*t.det (t.pair d)
  rw [(g.hit d hd).2,Nat.cast_mul]
  ring

theorem Bin.sum (g : t.Bin G) (f : ℤ × ℤ → ℂ) :
    (∑ x ∈ G, f x) = ∑ d ∈ b.D, f (t.pair d) := by
  symm
  apply sum_bij (fun d _ => t.pair d)
  · exact fun d hd => (g.hit d hd).1
  · intro d hd e he h
    have ha := (g.hit d hd).2.symm.trans ((congrArg t.det h).trans (g.hit e he).2)
    have hn : -b.sgn ≠ 0 := by rcases g.sign with h|h <;> omega
    exact_mod_cast mul_left_cancel₀ hn ha
  · intro x hx
    obtain ⟨d,hd,he⟩ := g.covers x hx
    have hu := g.range _ (g.hit d hd).1 x hx
    have h₁ := D_unique g.cp.isCoprime (h:=t.i d) (k:=t.i' d) (h':=x.1) (k':=x.2)
      hu.1 hu.2 ((g.hit d hd).2.trans he.symm)
    exact ⟨d,hd,Prod.ext h₁.1 h₁.2⟩
  · intros; rfl

def actualBin (t : Track23 b) (G : Finset (ℤ × ℤ)) (h : Cover C Q)
    (R : ℕ) (N : Finset ℕ) (W : ℕ → ℝ) :=
  ∑ k ∈ b.K, if k.Coprime b.r.natAbs then b.φ.f (Real.log (k*b.P:ℕ)) *
    ∑ x ∈ G, cross23 h t.a.p b.X R N W b.r k b.j t.j' x.1 x.2 else 0

theorem Bin.reindex (g : t.Bin G) (h : Cover C Q) (R : ℕ) (N : Finset ℕ) (W : ℕ → ℝ) :
    t.actualBin G h R N W = t.originalBlock h R N W := by
  rw [actualBin,originalBlock,total,sum_comm (s:=b.D)]
  apply sum_congr rfl
  intro k _
  by_cases hc : k.Coprime b.r.natAbs
  · rw [if_pos hc,g.sum,mul_sum]
    simp only [if_pos hc,pair]
  · simp [hc]
end Track23
end MX19
