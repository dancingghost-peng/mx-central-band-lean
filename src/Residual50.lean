import Both50
open Finset Filter
noncomputable section
namespace MX50
open MX MX18 MX19 MX19.Estimate MX48 MX49
open scoped FourierTransform ContDiff Classical
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 18000
open Real
variable {H W X i d R : ℕ} {hw : 0 < W} {κ : Key} {Q : Finset ℕ} {hq : ∀ q ∈ Q, 1 < q}

variable {j v U D : ℕ} {r : ℤ}


def reducedSquare (diag : Bool) (H i : ℕ) (hw : 0 < W) (X : ℕ) (κ : Key) (hq : ∀ q ∈ Q, 1 < q)
    (d D m₁ m₂ : ℕ) (b : ℝ) :=
  let h := cover H i hw X κ hq d
  let R := radius H i d D
  let a := (MX49.plan H i hw X D hq d).a κ
  let S := shortAxis (cell H i hw X κ)
  2*(∑ r ∈ (records h R).image Rec.r, ∑ j ∈ S, ∑ v ∈ S,
     keep diag H i hw X κ hq d D m₂ b r j v) +
  2*(∑ t ∈ a.T, a.W t * (truncFee h (M H i).test R t m₁ (firstCut H i d))^2)
theorem joint_of_mem (f : Frame H i d)
    (hr : r ∈ (records (cover H i hw X κ hq d) R).image Rec.r)
    (hj : j ∈ shortAxis (cell H i hw X κ)) (hv : v ∈ shortAxis (cell H i hw X κ))
    (hd : r ∣ (j:ℤ)-v) : Joint H i X R j v r :=
  ⟨axis hj,axis hv,hd,(rs_info f.location.2.1 hr).1,(rs_info f.location.2.1 hr).2⟩

def billR (diag : Bool) (H i : ℕ) (hw : 0 < W) (X : ℕ) (κ : Key) (hq : ∀ q ∈ Q, 1 < q)
    (d D m₁ m₂ : ℕ) :=
  let h := cover H i hw X κ hq d
  let p := (M H i).test
  let R := radius H i d D
  let a := (MX49.plan H i hw X D hq d).a κ
  ‖zeroMode h p‖ + ‖corrections h p X‖ +
  (‖paired h p X (fun q u v => near q R u v)‖ +
    Real.sqrt ((((records h R).image Rec.key).card:ℝ) *
      (a.B^2 * reducedSquare diag H i hw X κ hq d D m₁ m₂ (bOf H i d))))

def amountR (diag : Bool) (H i : ℕ) (hw : 0 < W) (X : ℕ) (hq : ∀ q ∈ Q, 1 < q) (d D m₁ m₂ t : ℕ) :=
  let l := lab H i
  let g := (l.grid hw).prune X
  let inner := ∑ k ∈ g.good (Labels.lower H) t,
    ((band Q d).card:ℝ)*beta2 (g.cell k)*billR diag H i hw X k hq d D m₁ m₂/16
  Real.sqrt ((l.I.card:ℝ)*(2*W)^4 * inner) + g.endpoint (band Q d) X t +
    boundaryCharge ((l.grid hw).removed X (Labels.lower H) t) (band Q d) X

def chargesR (diag : Bool) (H : ℕ) (hw : 0 < W) (X : ℕ) (hq : ∀ q ∈ Q, 1 < q) (D m₁ m₂ t : ℕ) :=
  max (debit (table H hw) X t Q)
    (∑ i ∈ indices H, ∑ d ∈ bands Q, amountR diag H i hw X hq d D m₁ m₂ t)
def sumsR (diag : Bool) (H : ℕ) (hw : 0 < W) (X : ℕ) (hq : ∀ q ∈ Q, 1 < q) (D m₁ m₂ : ℕ) :=
  insert 0 ((Icc (H/3) (H/2)).image (chargesR diag H hw X hq D m₁ m₂))
def priceR (diag : Bool) (H : ℕ) (hw : 0 < W) (X : ℕ) (hq : ∀ q ∈ Q, 1 < q) (D m₁ m₂ : ℕ) :=
  (sumsR diag H hw X hq D m₁ m₂).max' (insert_nonempty ..)

end MX50
