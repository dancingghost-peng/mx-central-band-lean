import End51
open Finset Filter
noncomputable section
namespace MX52
open MX MX18 MX19 MX19.Estimate MX48 MX49
open scoped FourierTransform ContDiff Classical
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 18000
open Real MX19.Estimate.Spec MX50
variable {H W X i d R : ℕ} {hw : 0 < W} {κ : Key} {Q : Finset ℕ} {hq : ∀ q ∈ Q, 1 < q}

variable {j v U D : ℕ} {r : ℤ}

def specOnly (H i X d D : ℕ) (b : ℝ) (r : ℤ) (j v : ℕ) :=
  let U := firstCut H i d
  let n := nextCut H i d j v
  if Pair H i X (radius H i d D) U j v r then
    ∑ _e ∈ tags U j v,
      MX50.factor H i d * (
      ((n:ℝ)+1)*(24*(Qs d).n*(H:ℝ)^(b-1/125)))
  else 0

def square52 (H i : ℕ) (hw : 0 < W) (X : ℕ) (κ : Key) (hq : ∀ q ∈ Q, 1 < q)
    (d D m₁ : ℕ) (b : ℝ) :=
  let h := cover H i hw X κ hq d
  let R := radius H i d D
  let a := (MX49.plan H i hw X D hq d).a κ
  let S := shortAxis (cell H i hw X κ)
  2*(∑ r ∈ (records h R).image Rec.r, ∑ j ∈ S, ∑ v ∈ S,
     specOnly H i X d D b r j v) +
  2*(∑ t ∈ a.T, a.W t * (truncFee h (M H i).test R t m₁ (firstCut H i d))^2)
def bill52 (H i : ℕ) (hw : 0 < W) (X : ℕ) (κ : Key) (hq : ∀ q ∈ Q, 1 < q)
    (d D m₁ : ℕ) :=
  let h := cover H i hw X κ hq d
  let p := (M H i).test
  let R := radius H i d D
  let a := (MX49.plan H i hw X D hq d).a κ
  ‖zeroMode h p‖ + ‖corrections h p X‖ +
  (‖paired h p X (fun q u v => near q R u v)‖ +
    Real.sqrt ((((records h R).image Rec.key).card:ℝ) *
      (a.B^2 * square52 H i hw X κ hq d D m₁ (bOf H i d))))

def amount52 (H i : ℕ) (hw : 0 < W) (X : ℕ) (hq : ∀ q ∈ Q, 1 < q) (d D m₁ t : ℕ) :=
  let l := lab H i
  let g := (l.grid hw).prune X
  let inner := ∑ k ∈ g.good (Labels.lower H) t,
    ((band Q d).card:ℝ)*beta2 (g.cell k)*bill52 H i hw X k hq d D m₁/16
  Real.sqrt ((l.I.card:ℝ)*(2*W)^4 * inner) + g.endpoint (band Q d) X t +
    boundaryCharge ((l.grid hw).removed X (Labels.lower H) t) (band Q d) X

def charges52 (H : ℕ) (hw : 0 < W) (X : ℕ) (hq : ∀ q ∈ Q, 1 < q) (D m₁ t : ℕ) :=
  max (debit (table H hw) X t Q)
    (∑ i ∈ indices H, ∑ d ∈ bands Q, amount52 H i hw X hq d D m₁ t)
def sums52 (H : ℕ) (hw : 0 < W) (X : ℕ) (hq : ∀ q ∈ Q, 1 < q) (D m₁ : ℕ) :=
  insert 0 ((Icc (H/3) (H/2)).image (charges52 H hw X hq D m₁))
def price52 (H : ℕ) (hw : 0 < W) (X : ℕ) (hq : ∀ q ∈ Q, 1 < q) (D m₁ : ℕ) :=
  (sums52 H hw X hq D m₁).max' (insert_nonempty ..)



end MX52
