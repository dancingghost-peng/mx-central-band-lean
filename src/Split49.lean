import Guard49
import Fiber49
open Finset Filter
noncomputable section
namespace MX49
open MX MX19 MX18 MX48
open scoped Classical ContDiff
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
variable {H W X i d R : ℕ} {hw : 0 < W} {κ : Key} {Q : Finset ℕ} {hq : ∀ q ∈ Q, 1 < q}

def paid (h : Cover (cell H i hw X κ) (band Q d)) (R U : ℕ) (r : ℤ) (j v : ℕ) :=
  let f := chunk h (M H i).test X R (N H i) (K H i) r j v
  if j = v then f (plane U)
  else if r ∣ (j:ℤ)-v then
    if j.Coprime v then ∑ e ∈ tags U j v, f (shell U j v e)
    else f (plane U)
  else 0

theorem paid_exact (h : Cover (cell H i hw X κ) (band Q d)) (R U : ℕ) (r : ℤ) (j v : ℕ) :
    paid h R U r j v =
      ∑ e ∈ tags U j v, chunk h (M H i).test X R (N H i) (K H i) r j v (shell U j v e) := by
  unfold paid
  dsimp only
  rw [fiber_sum]
  split
  · rfl
  split
  · split
    · rfl
    · rfl
  · rename_i he
    exact (blocked _ _ _ _ _ _ _ _ _ _ he).symm

theorem enlarged_to_shells (hn : narrow H i d) {U : ℕ} (hu : 0 < U) (m : ℕ) :
    let h := cover H i hw X κ hq d
    let a := guarded H i hw X κ hq d R hn
    let J := shortAxis (cell H i hw X κ)
    enlarged h (M H i).test X R a.T a.W ≤
      2*(∑ r ∈ (records h R).image Rec.r, ∑ j ∈ J, ∑ v ∈ J, paid h R U r j v).re +
      2*(∑ t ∈ a.T, a.W t * (truncFee h (M H i).test R t m U)^2) := by
  intro h a J
  simp only [paid_exact]
  rw [← real_square,Complex.ofReal_re]
  exact trunc_sq h _ (smooth hq) X R a.T a.W a.pos (by positivity : (0:ℝ)<U)
    m (frequencies U) (freq_out U)

structure Axes (H i X j : ℕ) : Prop where
  big : 1 < j
  rough : MX48.rough (MX48.cut H) j
  span : Inside (sizes H i).j j
  sq : Squarefree j
  cop : j.Coprime X
theorem axis {j : ℕ} (h : j ∈ shortAxis (cell H i hw X κ)) : Axes H i X j := by
  obtain ⟨a,ha,rfl⟩ := mem_image.mp h
  have hu := inn_info ha
  obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
  have hq := (mem_filter.mp (mem_filter.mp hx).1).2
  exact ⟨hu.2.1.1,hu.2.1.2,hu.2.2.1,hq.2,Nat.Coprime.of_dvd_left (dvd_mul_left _ _) hq.1⟩

structure Pair (H i X R U j v : ℕ) (r : ℤ) : Prop where
  left : Axes H i X j
  right : Axes H i X v
  diff : j ≠ v
  cop : j.Coprime v
  div : r ∣ (j:ℤ)-v
  far : (R:ℤ)<r ∨ r < -(R:ℤ)
  small : r.natAbs ≤ ⌊MX48.cut H⌋₊
  low : U ≤ ⌊MX48.cut H⌋₊
  width : 2*U < (sizes H i).j

variable {U j v : ℕ} {r : ℤ}
theorem pair_of_mem (hn : narrow H i d) (hl : U ≤ ⌊MX48.cut H⌋₊)
    (hu : 2*U < (sizes H i).j)
    (hr : r ∈ (records (cover H i hw X κ hq d) R).image Rec.r)
    (hj : j ∈ shortAxis (cell H i hw X κ)) (hv : v ∈ shortAxis (cell H i hw X κ))
    (he : j ≠ v) (hd : r ∣ (j:ℤ)-v) (hc : j.Coprime v) :
    Pair H i X R U j v r :=
  ⟨axis hj,axis hv,he,hc,hd,(rs_info hn hr).1,(rs_info hn hr).2,hl,hu⟩
namespace Pair
variable (a : Pair H i X R U j v r)
include a
theorem rpos : 0 < r.natAbs := by have := a.far; omega
theorem units : (j*v).Coprime r.natAbs :=
  (short_cp a.left.big a.left.rough a.rpos a.small).mul_left
    (short_cp a.right.big a.right.rough a.rpos a.small)
theorem gap {x y : ℤ × ℤ} (hx : x ∈ plane U) (hy : y ∈ plane U) :
    (x.1-y.1).natAbs < j ∧ (x.2-y.2).natAbs < v := by
  have := in_plane hx
  have := in_plane hy
  have := a.width
  have := a.left.span.2.1
  have := a.right.span.2.1
  omega
theorem primitive {x : ℤ × ℤ} (hx : x ∈ plane U) :
    (j*v).Coprime (Δ j v x).natAbs := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := in_plane hx
  have ha := short_cp a.left.big a.left.rough h₁ (h₂.trans a.low)
  have hb := short_cp a.right.big a.right.rough h₃ (h₄.trans a.low)
  have hj : IsCoprime (Δ j v x) (j:ℤ) := by
    rw [gcd_shift23 (show Δ j v x = x.1*v+(-x.2)*j by unfold Δ; ring)]
    exact (ha.isCoprime.symm.of_isCoprime_of_dvd_left Int.dvd_natAbs_self).mul_left
      a.cop.isCoprime.symm
  have hv : IsCoprime (Δ j v x) (v:ℤ) := by
    rw [gcd_shift23 (show Δ j v x = (-x.2)*j+x.1*v by unfold Δ; ring)]
    exact (hb.isCoprime.symm.of_isCoprime_of_dvd_left
      (by rw [neg_dvd]; exact Int.dvd_natAbs_self : -x.2 ∣ (x.2.natAbs:ℤ))).mul_left
      a.cop.isCoprime
  rw [← Nat.isCoprime_iff_coprime,Nat.cast_mul]
  exact (hj.mul_right hv).symm.of_isCoprime_of_dvd_right Int.natAbs_dvd_self
end Pair
end MX49
