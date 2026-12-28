import Fill49
open Finset Filter
noncomputable section
namespace MX49
open MX MX19 MX18 MX48
open scoped Classical ContDiff
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
open MX19.Estimate MX19.Estimate.Spec MX19.Bands23 MX19.Track23
open Real
variable {H W X i d R : ℕ} {hw : 0 < W} {κ : Key} {Q : Finset ℕ} {hq : ∀ q ∈ Q, 1 < q}

variable {B : ℝ} {D : ℕ}
def squareBill (H i : ℕ) (hw : 0 < W) (X : ℕ) (κ : Key) (hq : ∀ q ∈ Q, 1 < q)
    (d D m₁ m₂ : ℕ) (b : ℝ) :=
  let h := cover H i hw X κ hq d
  let R := radius H i d D
  let a := (MX49.plan H i hw X D hq d).a κ
  let T := shortAxis (cell H i hw X κ)
  let U := firstCut H i d
  2*(∑ r ∈ (records h R).image Rec.r, ∑ j ∈ T, ∑ v ∈ T,
     ledger H i hw X κ hq d D U (nextCut H i d) m₂ b r j v) +
  2*(∑ t ∈ a.T, a.W t * (truncFee h (M H i).test R t m₁ U)^2)

def bOf (H i d : ℕ) := if u : Nonempty (Frame H i d) then (Classical.choice u).b else 0
theorem square_all (he : Tile.Uniform H D) (s : Small H B) (hm : ∀ q ∈ Q, Thin H B q)
    (hi : i ∈ indices H) (hd : d ∈ bands Q) (hx : H ≤ X) (hX : X < 2*H) (m₁ m₂ : ℕ) :
    let a := (MX49.plan H i hw X D hq d).a κ
    enlarged (cover H i hw X κ hq d) (M H i).test X (radius H i d D) a.T a.W ≤
      squareBill H i hw X κ hq d D m₁ m₂ (bOf H i d) := by
  have hf := frame s hm hq hi hd
  let f := Classical.choice hf
  unfold bOf
  rw [dif_pos hf]
  exact reduced he f.location.1 f.first_info.1 f.location.2.1 (f.fits hi hx hX hw κ hq) m₁ m₂

theorem classified (s : Small H B) (hm : ∀ q ∈ Q, Thin H B q)
    (hi : i ∈ indices H) (hd : d ∈ bands Q) {r : ℤ} {j v : ℕ}
    (hr : r ∈ (records (cover H i hw X κ hq d) R).image Rec.r)
    (hj : j ∈ shortAxis (cell H i hw X κ)) (hv : v ∈ shortAxis (cell H i hw X κ)) :
    j = v ∨ ¬ r ∣ (j:ℤ)-v ∨ ¬j.Coprime v ∨ Pair H i X R (firstCut H i d) j v r := by
  obtain ⟨f⟩ := frame s hm hq hi hd
  by_cases he : j = v
  · exact .inl he
  by_cases hu : r ∣ (j:ℤ)-v
  · by_cases hc : j.Coprime v
    · exact .inr (.inr (.inr (pair_of_mem f.location.2.1 f.first_info.2.2.2.1
        f.first_info.2.2.2.2 hr hj hv he hu hc)))
    · exact .inr (.inr (.inl hc))
  · exact .inr (.inl hu)

def invoice (H i : ℕ) (hw : 0 < W) (X : ℕ) (κ : Key) (hq : ∀ q ∈ Q, 1 < q)
    (d D m₁ m₂ : ℕ) :=
  let h := cover H i hw X κ hq d
  let p := (M H i).test
  let R := radius H i d D
  let a := (MX49.plan H i hw X D hq d).a κ
  ‖zeroMode h p‖ + ‖corrections h p X‖ +
  (‖paired h p X (fun q u v => near q R u v)‖ +
    Real.sqrt ((((records h R).image Rec.key).card:ℝ) *
      (a.B^2 * squareBill H i hw X κ hq d D m₁ m₂ (bOf H i d))))

def amount (H i : ℕ) (hw : 0 < W) (X : ℕ) (hq : ∀ q ∈ Q, 1 < q) (d D m₁ m₂ t : ℕ) :=
  let l := lab H i
  let g := (l.grid hw).prune X
  let inner := ∑ k ∈ g.good (Labels.lower H) t,
    ((band Q d).card:ℝ)*beta2 (g.cell k)*invoice H i hw X k hq d D m₁ m₂/16
  Real.sqrt ((l.I.card:ℝ)*(2*W)^4 * inner) + g.endpoint (band Q d) X t +
    boundaryCharge ((l.grid hw).removed X (Labels.lower H) t) (band Q d) X

theorem amount_le (he : Tile.Uniform H D) (s : Small H B) (hm : ∀ q ∈ Q, Thin H B q)
    (hi : i ∈ indices H) (hd : d ∈ bands Q) (hx : H ≤ X) (hX : X < 2*H) (m₁ m₂ t : ℕ) :
    (MX49.plan H i hw X D hq d).amount t ≤ amount H i hw X hq d D m₁ m₂ t := by
  unfold Plan.amount amount
  dsimp only
  gcongr with k hk
  · unfold beta2
    positivity
  · change chargeWindow (M H i).test X ((MX49.plan H i hw X D hq d).a k) ≤ _
    unfold chargeWindow invoice
    dsimp only
    exact add_le_add le_rfl (add_le_add le_rfl (Real.sqrt_le_sqrt
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (square_all (hw:=hw) (κ:=k) (hq:=hq) he s hm hi hd hx hX m₁ m₂) (sq_nonneg _))
        (Nat.cast_nonneg _))))
end MX49
