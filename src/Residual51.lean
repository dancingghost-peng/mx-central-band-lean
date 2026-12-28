import Rows51
import Project51
open Finset Filter
noncomputable section
namespace MX51
open MX MX18 MX19 MX19.Estimate MX48 MX49
open scoped FourierTransform ContDiff Classical
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 18000
open Real MX19.Estimate.Spec MX50
variable {H W X i d R : ℕ} {hw : 0 < W} {κ : Key} {Q : Finset ℕ} {hq : ∀ q ∈ Q, 1 < q}

variable {j v U D : ℕ} {r : ℤ}


theorem active (w : Weil42) (f : Frame H i d) (hs : Divs H) (hu : Uniform H) (hX : X < 2*H)
    (hr : r ∈ (records (cover H i hw X κ hq d) (radius H i d D)).image Rec.r)
    (hj : j ∈ shortAxis (cell H i hw X κ)) (hv : v ∈ shortAxis (cell H i hw X κ))
    (m : ℕ) (b : ℝ)
    (hn : changeRow H i hw X κ hq d D m b r j v ≠ 0) :
    j ≠ v ∧ ¬j.Coprime v ∧ r ∣ (j:ℤ)-v ∧
      |changeRow H i hw X κ hq d D m b r j v| ≤ each H i d := by
  unfold changeRow regularOnly at hn ⊢
  dsimp only at hn ⊢
  rw [keep_eq] at hn ⊢
  by_cases hp : Pair H i X (radius H i d D) (firstCut H i d) j v r
  · rw [if_neg (by simp [hp.diff]),dif_pos hp,regular hp,sub_self] at hn
    exact False.elim (hn rfl)
  rw [dif_neg hp,sub_zero] at hn ⊢
  have he : j ≠ v := fun h => hn (if_pos ⟨rfl,h⟩)
  rw [if_neg (by simp [he])] at hn ⊢
  have hd : r ∣ (j:ℤ)-v := by by_contra h;exact hn (closed h)
  have hc : ¬j.Coprime v := fun h => hp (pair_of_mem f.location.2.1 f.first_info.2.2.2.1
    f.first_info.2.2.2.2 hr hj hv he hd h)
  have h₁ : r.natAbs*(Qs d).n ≤ 8*(N H i).n := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hr
    exact (rec_info hx).2.1
  exact ⟨he,hc,hd,one_side w f hs hu (joint_of_mem f hr hj hv hd) hX h₁ hc hw κ hq m b⟩

def squareCap (H i d : ℕ) : ℝ := 2*(volume51 H i*each H i d)

def square51 (H i : ℕ) (hw : 0 < W) (X : ℕ) (κ : Key) (hq : ∀ q ∈ Q, 1 < q)
    (d D m₁ m₂ : ℕ) (b : ℝ) :=
  let h := cover H i hw X κ hq d
  let R := radius H i d D
  let a := (MX49.plan H i hw X D hq d).a κ
  let S := shortAxis (cell H i hw X κ)
  2*(∑ r ∈ (records h R).image Rec.r, ∑ j ∈ S, ∑ v ∈ S,
     regularOnly H i X d D m₂ b r j v) +
  2*(∑ t ∈ a.T, a.W t * (truncFee h (M H i).test R t m₁ (firstCut H i d))^2)
def bill51 (H i : ℕ) (hw : 0 < W) (X : ℕ) (κ : Key) (hq : ∀ q ∈ Q, 1 < q)
    (d D m₁ m₂ : ℕ) :=
  let h := cover H i hw X κ hq d
  let p := (M H i).test
  let R := radius H i d D
  let a := (MX49.plan H i hw X D hq d).a κ
  ‖zeroMode h p‖ + ‖corrections h p X‖ +
  (‖paired h p X (fun q u v => near q R u v)‖ +
    Real.sqrt ((((records h R).image Rec.key).card:ℝ) *
      (a.B^2 * square51 H i hw X κ hq d D m₁ m₂ (bOf H i d))))

def amount51 (H i : ℕ) (hw : 0 < W) (X : ℕ) (hq : ∀ q ∈ Q, 1 < q) (d D m₁ m₂ t : ℕ) :=
  let l := lab H i
  let g := (l.grid hw).prune X
  let inner := ∑ k ∈ g.good (Labels.lower H) t,
    ((band Q d).card:ℝ)*beta2 (g.cell k)*bill51 H i hw X k hq d D m₁ m₂/16
  Real.sqrt ((l.I.card:ℝ)*(2*W)^4 * inner) + g.endpoint (band Q d) X t +
    boundaryCharge ((l.grid hw).removed X (Labels.lower H) t) (band Q d) X

def charges51 (H : ℕ) (hw : 0 < W) (X : ℕ) (hq : ∀ q ∈ Q, 1 < q) (D m₁ m₂ t : ℕ) :=
  max (debit (table H hw) X t Q)
    (∑ i ∈ indices H, ∑ d ∈ bands Q, amount51 H i hw X hq d D m₁ m₂ t)
def sums51 (H : ℕ) (hw : 0 < W) (X : ℕ) (hq : ∀ q ∈ Q, 1 < q) (D m₁ m₂ : ℕ) :=
  insert 0 ((Icc (H/3) (H/2)).image (charges51 H hw X hq D m₁ m₂))
def price51 (H : ℕ) (hw : 0 < W) (X : ℕ) (hq : ∀ q ∈ Q, 1 < q) (D m₁ m₂ : ℕ) :=
  (sums51 H hw X hq D m₁ m₂).max' (insert_nonempty ..)


end MX51
