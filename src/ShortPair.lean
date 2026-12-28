import Geometric
open MeasureTheory Real FourierTransform
open scoped FourierTransform SchwartzMap RealInnerProductSpace ContDiff
noncomputable section
namespace MX18
set_option autoImplicit false
set_option maxHeartbeats 1200000

open Finset

/-- Raw geometric side of the pointwise trace, not an estimate. -/
def KloostermanEntries (level : ℕ) (K : ℝ → ℂ) (M : ℕ → ℕ → ℝ) :=
  ∀ m n : ℕ, 0 < m → 0 < n →
    HasSum (fun u : UnitIndex level => geometric K m n u) (M m n:ℂ)

def shortPair (M : ℕ → ℕ → ℝ) (S : Finset ℕ) (w : ℕ → ℂ) (d e : ℕ) :=
  ∑ l ∈ S, ∑ k ∈ S, (w l * star (w k)) * (M (d*l) (e*k) : ℂ)

def intSet (S : Finset ℕ) := S.image (fun n : ℕ => (n:ℤ))

variable {level P d e N L : ℕ} {a : ℤ} {K : ℝ → ℂ} {M : ℕ → ℕ → ℝ}
  {C : ℝ} {S : Finset ℕ} {p q : Test} {b : Scale}

structure Regular (level : ℕ) (K : ℝ → ℂ) (p q : Test) (b : Scale)
    (d e : ℕ) (a : ℤ) (S : Finset ℕ) : Prop where
  ready : ∀ u : UnitIndex level, PSReady (b.opened K p q d e a u) (intSet S)
  y : ∀ u : UnitIndex level, ∀ j : ℤ, j ∉ intSet S → ∀ x, b.opened K p q d e a u x j = 0

theorem integer_samples (S : Finset ℕ) (f : ℝ → ℂ) :
    ∑ x ∈ intSet S, f x = ∑ k ∈ S, f k := by
  unfold intSet
  rw [sum_image (by intro i _ j _ h; exact Int.ofNat_inj.mp h)]
  simp

theorem short_identity (h : KloostermanEntries level K M) (hd : 0 < d) (he : 0 < e)
    (hs : ∀ l ∈ S, 0 < l) (hq : ∀ x, q.read x = star (p.read x))
    (hb : scaleMatches b d e) (reg : Regular level K p q b d e a S) :
    HasSum (b.physicalSum K p q d e a (intSet S) (level:=level))
      (shortPair M S (axisWeight p b.Y b.r a) d e) := by
  let w := axisWeight p b.Y b.r a
  let R := fun (l k : ℕ) (u : UnitIndex level) =>
    (w l * star (w k)) * geometric K (d*l) (e*k) u
  have ho (l : ℕ) (hl : l ∈ S) :
      HasSum (fun u => ∑ k ∈ S, R l k u) (∑ k ∈ S, w l * star (w k) * (M (d*l) (e*k):ℂ)) := by
    apply hasSum_sum (f:=R l)
    intro k hk
    exact (h _ _ (Nat.mul_pos hd (hs l hl)) (Nat.mul_pos he (hs k hk))).mul_left _
  apply (hasSum_sum (f:=fun l u => ∑ k ∈ S, R l k u) ho).congr_fun
  intro u
  unfold Scale.physicalSum
  rw [integer_samples S (fun x => ∑' j : ℤ, b.opened K p q d e a u x j)]
  apply sum_congr rfl
  intro l _
  rw [tsum_eq_sum (s:=intSet S) (fun j hj => reg.y u j hj l),
      integer_samples S (b.opened K p q d e a u l)]
  exact sum_congr rfl fun k _ => opened_eq K p q b a hq hb hd he u l k

theorem short_bound (h : KloostermanEntries level K M) (bk : BK K C)
    (hl : P ∣ level) (g : RangeData b P d e N L) (he : 0 < e)
    (hs : ∀ l ∈ S, 0 < l) (hq : ∀ x, q.read x = star (p.read x))
    (hb : scaleMatches b d e) (reg : Regular level K p q b d e a S) :
    ‖shortPair M S (axisWeight p b.Y b.r a) d e‖ ≤
       2 * Lattice.rate b d P N L (testCost p q C) := by
  rw [← (short_identity h g.hd he hs hq hb reg).tsum_eq]
  exact (b.opened_bound K p q d e a hl bk g _ reg.ready).2
end MX18
