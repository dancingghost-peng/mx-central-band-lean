import Finish52
open Finset Filter
noncomputable section
namespace MX53
open MX MX18 MX19 MX19.Estimate MX48 MX49
open scoped FourierTransform ContDiff Classical
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 18000
open Real MX50 MX52A
variable {H W X i d R : ℕ} {hw : 0 < W} {κ : Key} {Q : Finset ℕ} {hq : ∀ q ∈ Q, 1 < q}

variable {j v U D : ℕ} {r : ℤ}

def bill53 (H i : ℕ) (hw : 0 < W) (X : ℕ) (κ : Key) (hq : ∀ q ∈ Q, 1 < q)
    (d : ℕ) :=
  let h := cover H i hw X κ hq d
  let p := (M H i).test
  ‖zeroMode h p‖ + ‖corrections h p X‖

def amount53 (H i : ℕ) (hw : 0 < W) (X : ℕ) (hq : ∀ q ∈ Q, 1 < q) (d t : ℕ) :=
  let l := lab H i
  let g := (l.grid hw).prune X
  let inner := ∑ k ∈ g.good (Labels.lower H) t,
    ((band Q d).card:ℝ)*beta2 (g.cell k)*bill53 H i hw X k hq d/16
  Real.sqrt ((l.I.card:ℝ)*(2*W)^4 * inner) + g.endpoint (band Q d) X t +
    boundaryCharge ((l.grid hw).removed X (Labels.lower H) t) (band Q d) X

def charges53 (H : ℕ) (hw : 0 < W) (X : ℕ) (hq : ∀ q ∈ Q, 1 < q) (t : ℕ) :=
  max (debit (table H hw) X t Q)
    (∑ i ∈ indices H, ∑ d ∈ bands Q, amount53 H i hw X hq d t)
def sums53 (H : ℕ) (hw : 0 < W) (X : ℕ) (hq : ∀ q ∈ Q, 1 < q) :=
  insert 0 ((Icc (H/3) (H/2)).image (charges53 H hw X hq))
def price53 (H : ℕ) (hw : 0 < W) (X : ℕ) (hq : ∀ q ∈ Q, 1 < q) :=
  (sums53 H hw X hq).max' (insert_nonempty ..)





end MX53
