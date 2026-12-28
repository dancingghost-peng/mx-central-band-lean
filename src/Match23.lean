import Choice23
open Finset
open MeasureTheory Real FourierTransform
open scoped FourierTransform ContDiff
noncomputable section
namespace MX19
set_option autoImplicit false
set_option maxHeartbeats 2200000
open MX18

open MX

namespace Lane
variable (s : Lane)
def interval (N Q : Finset ℕ) :=
  (Q.image (fun q : ℕ => (q:ℤ))).filter fun q =>
    s.n q ∈ N.image (fun n : ℕ => (n:ℤ)) ∧ q+s.δ ∈ Q.image (fun q : ℕ => (q:ℤ))

theorem interval_ok {N Q : Finset ℕ} {q : ℤ} (h : q ∈ s.interval N Q) :
    q.toNat ∈ Q ∧ (q.toNat:ℤ) = q ∧
    (s.n q).toNat ∈ N ∧ ((s.n q).toNat:ℤ) = s.n q ∧
    (q+s.δ).toNat ∈ Q ∧ ((q+s.δ).toNat:ℤ) = q+s.δ := by
  have hi (I : Finset ℕ) (w : ℤ) (hw : w ∈ I.image (fun i : ℕ => (i:ℤ))) :
      w.toNat ∈ I ∧ (w.toNat:ℤ) = w := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hw
    simp [hi]
  obtain ⟨h₁,h₂,h₃⟩ := mem_filter.mp h
  exact ⟨(hi _ _ h₁).1,(hi _ _ h₁).2,(hi _ _ h₂).1,(hi _ _ h₂).2,hi _ _ h₃⟩

def pairs (N Q : Finset ℕ) (R k j j' : ℕ) :=
  (N ×ˢ Q ×ˢ Q).filter fun w => admissible R (s.r,w.1,k) j w.2.1 ∧
      admissible R (s.r,w.1,k) j' w.2.2

variable {R k j j' : ℕ}
theorem match_sum (N Q : Finset ℕ) (hq : ∀ q ∈ Q, 1 < q)
    (hr : (R:ℤ)<s.r ∨ s.r < -(R:ℤ)) (hb : s.b = k*j) (hB : s.B = k*j')
    (hv : s.v ∣ s.B) (f : ℕ → ℕ → ℕ → ℂ) :
    (∑ w ∈ s.pairs N Q R k j j', f w.1 w.2.1 w.2.2) =
    ∑ q ∈ s.interval N Q, if IsCoprime (s.n q) (s.c:ℤ) then
      f (s.n q).toNat q.toNat (q+s.δ).toNat else 0 := by
  rw [← sum_filter]
  symm
  apply sum_bij (fun q _ => ((s.n q).toNat,q.toNat,(q+s.δ).toNat))
  · intro q he
    obtain ⟨h,hu⟩ := mem_filter.mp he
    obtain ⟨ha,ea,hb',eb,hc,ec⟩ := s.interval_ok h
    refine mem_filter.mpr ⟨mem_product.mpr ⟨hb',mem_product.mpr ⟨ha,hc⟩⟩,?_⟩
    apply (s.admissible_iff (Nat.lt_of_succ_lt (hq _ ha)) (Nat.lt_of_succ_lt (hq _ hc))
      hr hb hB hv).mpr
    simpa only [ea,eb,ec,true_and] using hu
  · intro q h t h' he
    have e : q.toNat = t.toNat := congrArg (fun w => w.2.1) he
    exact (s.interval_ok (mem_filter.mp h).1).2.1.symm.trans
      ((congrArg Nat.cast e).trans (s.interval_ok (mem_filter.mp h').1).2.1)
  · rintro ⟨n,q,q'⟩ he
    obtain ⟨hl,hu⟩ := mem_filter.mp he
    obtain ⟨hn,hl⟩ := mem_product.mp hl
    obtain ⟨ha,hc⟩ := mem_product.mp hl
    obtain ⟨ea,eb,ec⟩ := (s.admissible_iff (Nat.lt_of_succ_lt (hq _ ha))
      (Nat.lt_of_succ_lt (hq _ hc)) hr hb hB hv).mp hu
    refine ⟨q,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_image_of_mem _ ha,
      mem_image.mpr ⟨n,hn,ea⟩,mem_image.mpr ⟨q',hc,eb⟩⟩,ec⟩,?_⟩

    change (n:ℤ) = s.n q at ea
    change (q':ℤ) = q+s.δ at eb
    simp [← ea,← eb]
  · intro _ _; rfl
end Lane
end MX19
