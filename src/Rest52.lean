import End52
open Finset Filter
noncomputable section
namespace MX52A
open MX MX18 MX19 MX19.Estimate MX48 MX49
open scoped FourierTransform ContDiff Classical
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 18000
open Real MX19.Estimate.Spec MX50 MX52
variable {H W X i d R : ℕ} {hw : 0 < W} {κ : Key} {Q : Finset ℕ} {hq : ∀ q ∈ Q, 1 < q}

variable {j v U D : ℕ} {r : ℤ}

def billRest (H i : ℕ) (hw : 0 < W) (X : ℕ) (κ : Key) (hq : ∀ q ∈ Q, 1 < q)
    (d D : ℕ) :=
  let h := cover H i hw X κ hq d
  let p := (M H i).test
  let R := radius H i d D
  ‖zeroMode h p‖ + ‖corrections h p X‖ +
  ‖paired h p X (fun q u v => near q R u v)‖

def amountRest (H i : ℕ) (hw : 0 < W) (X : ℕ) (hq : ∀ q ∈ Q, 1 < q) (d D t : ℕ) :=
  let l := lab H i
  let g := (l.grid hw).prune X
  let inner := ∑ k ∈ g.good (Labels.lower H) t,
    ((band Q d).card:ℝ)*beta2 (g.cell k)*billRest H i hw X k hq d D/16
  Real.sqrt ((l.I.card:ℝ)*(2*W)^4 * inner) + g.endpoint (band Q d) X t +
    boundaryCharge ((l.grid hw).removed X (Labels.lower H) t) (band Q d) X

def chargesRest (H : ℕ) (hw : 0 < W) (X : ℕ) (hq : ∀ q ∈ Q, 1 < q) (D t : ℕ) :=
  max (debit (table H hw) X t Q)
    (∑ i ∈ indices H, ∑ d ∈ bands Q, amountRest H i hw X hq d D t)
def sumsRest (H : ℕ) (hw : 0 < W) (X : ℕ) (hq : ∀ q ∈ Q, 1 < q) (D : ℕ) :=
  insert 0 ((Icc (H/3) (H/2)).image (chargesRest H hw X hq D))
def priceRest (H : ℕ) (hw : 0 < W) (X : ℕ) (hq : ∀ q ∈ Q, 1 < q) (D : ℕ) :=
  (sumsRest H hw X hq D).max' (insert_nonempty ..)




end MX52A
