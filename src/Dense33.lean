import Old33
open Finset
open MeasureTheory Real FourierTransform
open scoped FourierTransform ContDiff
noncomputable section
namespace MX19
set_option autoImplicit false
set_option maxHeartbeats 2200000
open MX18
open Filter
open MX
open scoped Classical
namespace Estimate


namespace Spec
open Set

open scoped Topology
open scoped MatrixGroups UpperHalfPlane Modular Pointwise
open CongruenceSubgroup ModularGroup
variable {U : CuspSpace32} {J : Factors33} {n p k : ℕ} {h : Bool} {F G : Field31}

variable {s : Seeds32}
theorem dense33 (a : Forms33 U J) (c : Primitive33 s U) (sf : Squarefree n) (g : G ∈ U n h k)
    (zero : ∀ q, q ∣ n → ∀ f, rightWeight32 s q h k f → ∀ d, d ∣ n/q →
      pet32 (μ33 n) (dilate31 d ((s q h).F f)) G = 0) :
    pet32 (μ33 n) G G = 0 := by
  induction n using Nat.strong_induction_on generalizing G with
  | h n ih =>
    refine c.total sf ⟨g,?_⟩ ?_
    · rintro m p rfl hp b
      have hm := left33 sf
      let _ : Fact p.Prime := ⟨hp⟩
      obtain ⟨A,t,adj⟩ := down33 a sf g b
      have lt : m < m*p := by
        simpa using Nat.mul_lt_mul_of_pos_left hp.one_lt (Nat.pos_of_ne_zero hm.ne_zero)
      have na : pet32 (μ33 m) A A = 0 := by
        apply ih m lt hm t
        intro q hq f hf d hd
        have hf' := old_at33 a hm hq (c.member (hm.squarefree_of_dvd hq) hf) hd
        rw [← adj _ hf',dildil33]
        exact zero q (hq.trans (dvd_mul_right _ _)) f hf _ (stepdvd33 hq hd b)
      intro F u
      rw [adj F u]
      exact nullpair33 a hm t na F u
    intro f hf
    simpa only [dilone33] using zero n (dvd_refl _) f hf 1 (one_dvd _)

theorem span33 (a : Forms33 U J) (c : Primitive33 s U) : Span32 s Ω33 U where
  integrable _ sf _ _ _ g _ hq _ hf _ hd :=
    (int33 _ _ _).mpr (a.int sf
      (old_at33 a sf hq (c.member (sf.squarefree_of_dvd hq) hf) (Nat.dvd_of_mem_divisors hd)) g)
  dense _ sf _ _ _ g := dense33 a c sf g
  dilate _ sf _ _ _ hq _ hf _ hd :=
    old_at33 a sf hq (c.member (sf.squarefree_of_dvd hq) hf) hd
  linear := a.linear

end Spec

end Estimate
end MX19
