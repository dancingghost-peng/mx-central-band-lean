import Match23
import Square23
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
namespace Lane
variable (s : Lane)

def amplitude (h : Cover C Q) (p : Test) (W : ℕ → ℝ) (i i' q : ℤ) :=
  (W (s.n q).toNat:ℂ) * (amp23 h p q.toNat i * star (amp23 h p (q+s.δ).toNat i'))
def ra (X : ℕ) (q : ℤ) (u : ℕ) := (root X u ((s.n q).toNat%u):ℤ)

theorem roots_ok (N T : Finset ℕ) (ht : ∀ q ∈ T, 1 < q)
    {R k j j' : ℕ} (hr : (R:ℤ)<s.r ∨ s.r < -(R:ℤ))
    (hb : s.b = k*j) (hB : s.B = k*j') (hv : s.v ∣ s.B)
    (X : ℕ) (q : ℤ) (he : q ∈ s.interval N T) (hc : IsCoprime (s.n q) (s.c:ℤ)) :
    q ∣ s.n q*s.ra X q q.toNat-X ∧
      (q+s.δ) ∣ s.n q*s.ra X q (q+s.δ).toNat-X := by
  obtain ⟨h₁,e₁,_,en,h₂,e₂⟩ := s.interval_ok he
  have hg := (s.admissible_iff (n:=(s.n q).toNat) (Nat.lt_of_succ_lt (ht _ h₁))
    (Nat.lt_of_succ_lt (ht _ h₂)) hr hb hB hv).mpr
      (by simpa only [e₁,e₂,en,true_and] using hc)
  have ha := actual_root (X:=X) (ht _ h₁) hg.1.1
  have hb' := actual_root (X:=X) (ht _ h₂) hg.2.1
  change (q.toNat:ℤ) ∣ ((s.n q).toNat:ℤ)*s.ra X q q.toNat-X at ha
  change ((q+s.δ).toNat:ℤ) ∣ ((s.n q).toNat:ℤ)*s.ra X q (q+s.δ).toNat-X at hb'
  rw [e₁,en] at ha
  rw [e₂,en] at hb'
  exact ⟨ha,hb'⟩

theorem cross_poisson (h : Cover C Q) (p : Test) (hp : Smooth h p)
    (N : Finset ℕ) (W : ℕ → ℝ) (X : ℕ)
    {R k j j' : ℕ} (hr : (R:ℤ)<s.r ∨ s.r < -(R:ℤ))
    (hb : s.b = k*j) (hB : s.B = k*j') (hv : s.v ∣ s.B)
    (i i' : ℤ) (test : Test)
    (hout : ∀ q : ℤ, q ∉ s.interval N h.qs → test.f q = 0)
    (hs : ∀ q ∈ s.interval N h.qs, test.f q =
      s.amplitude h p W i i' q * (𝐞 (s.θ X i i' q):ℂ)) :
    cross23 h p X R N W s.r k j j' i i' =
      ∑' l : ℤ, dual23 test s.b s.v s.ι (-(X:ℤ)*s.det i i') l := by
  have hq (q : ℤ) (he : q ∈ s.interval N h.qs) : q ≠ 0 ∧ q+s.δ ≠ 0 := by
    obtain ⟨h₁,e₁,_,_,h₂,e₂⟩ := s.interval_ok he
    have := hp.1 _ h₁
    have := hp.1 _ h₂
    omega
  let f := fun n u v => (W n:ℂ) * (single23 h p X n u i * star (single23 h p X n v i'))
  rw [← s.pair_to_dual test (s.interval N h.qs) X i i' (s.amplitude h p W i i')
    (fun q => s.ra X q q.toNat) (fun q => s.ra X q (q+s.δ).toNat) hout hs hq
    (s.roots_ok N h.qs hp.1 hr hb hB hv X)]
  refine Eq.trans ?_ ((s.match_sum N h.qs hp.1 hr hb hB hv f).trans ?_)
  · rw [pairs,sum_filter,sum_product,cross23]
    apply sum_congr rfl
    intro n _
    rw [sum_product,gate23,gate23,star_sum,sum_mul,mul_sum]
    apply sum_congr rfl
    intro u _
    rw [mul_sum,mul_sum]
    apply sum_congr rfl
    intro v _
    by_cases h₁ : admissible R (s.r,n,k) j u <;>
      by_cases h₂ : admissible R (s.r,n,k) j' v <;> simp [h₁,h₂,f]
  · apply sum_congr rfl
    intro q he
    obtain ⟨_,e₁,_,_,_,e₂⟩ := s.interval_ok he
    have ea : (q.toNat:ℝ) = q := by rw [← Int.cast_natCast,e₁]
    have eb : ((q+s.δ).toNat:ℝ) = (q:ℝ)+s.δ := by rw [← Int.cast_natCast,e₂,Int.cast_add]
    split
    · simp only [f,single23,star_mul,← opposite,ea,eb,ra,Int.cast_natCast,
        amplitude,sub_eq_add_neg,AddChar.map_add_eq_mul,Circle.coe_mul]
      ring
    · rfl
end Lane
end MX19
