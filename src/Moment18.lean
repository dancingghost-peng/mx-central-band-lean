import Box
import Positive
import Remainder
open Finset
open scoped ContDiff
noncomputable section
namespace MX18
set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {P r level : ℕ} {T Y Z C V : ℝ} {I D S : Finset ℕ} {p : Test}
  {w ν : ℕ → ℝ} {eig : ℕ → ℕ → ℝ} {m : ℂ → ℂ}

/-- Manuscript 18 (3), with the Bessel kernel of (3.15), explicit spectral
cutoff, and no Poisson, decay, convergence or divisor-sum estimate as input.
The external inputs are the pointwise trace with positive unused spectrum,
smoothness of K and the one-dimensional BK Mellin lemma. -/
theorem moment18 (b : Box level P r Y Z D S p)
    (ht : 1 ≤ T) (hk : ContDiff ℝ ∞ (logKernel T))
    (mg : MellinData (logKernel T) m C)
    (tr : FullTrace level (logKernel T) I (tracedWeight w ν T) eig (diagonalT T))
    (hw : ∀ i ∈ I, 0 ≤ w i) (hν : ∀ i ∈ I, -(7/64)^2 ≤ ν i ∧ ν i ≤ T^2)
    (a : ℤ) (v : ℕ → ℂ) (hv : ∀ d ∈ D, ‖v d‖ ≤ 1)
    (hV : ∀ l ∈ S, ‖p.read (l/Y)‖ ≤ V) :
    moment I D S w eig v p Y r a ≤
      (diagonalT T * (b.W * ((D.card:ℝ)*S.card*V^2)) +
       (D.card:ℝ)^2 * ((32*((b.L:ℝ)+1)*b.U*tauMax b.N*testCost p p.dual C)/P *
         (Y^2 + 4*r*Z*Y))) / floorT := by
  rw [le_div_iff₀ floorT_pos,mul_comm _ floorT]
  exact (moment_floor ht hw hν D S eig v p Y r a).trans
    (moment_bound (b.band hk a) mg.raw.toBK (tr.entries mg) tr.tr (diag_pos _) v hv hV)
end MX18
