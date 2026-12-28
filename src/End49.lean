import Stage49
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

def charges (H : ℕ) (hw : 0 < W) (X : ℕ) (hq : ∀ q ∈ Q, 1 < q) (D m₁ m₂ t : ℕ) :=
  max (debit (table H hw) X t Q)
    (∑ i ∈ indices H, ∑ d ∈ bands Q, amount H i hw X hq d D m₁ m₂ t)
def sums (H : ℕ) (hw : 0 < W) (X : ℕ) (hq : ∀ q ∈ Q, 1 < q) (D m₁ m₂ : ℕ) :=
  insert 0 ((Icc (H/3) (H/2)).image (charges H hw X hq D m₁ m₂))
def totalPrice (H : ℕ) (hw : 0 < W) (X : ℕ) (hq : ∀ q ∈ Q, 1 < q) (D m₁ m₂ : ℕ) :=
  (sums H hw X hq D m₁ m₂).max' (insert_nonempty ..)

theorem price_le (he : Tile.Uniform H D) (s : Small H B) (hm : ∀ q ∈ Q, Thin H B q)
    (hx : H ≤ X) (hX : X < 2*H) (m₁ m₂ : ℕ) :
    MX49.price H hw X D hq ≤ totalPrice H hw X hq D m₁ m₂ := by
  apply max'_le
  intro x hx'
  rcases mem_insert.mp hx' with heq|ht
  · subst x
    exact le_max' _ _ (mem_insert_self ..)
  obtain ⟨t,hmem,rfl⟩ := mem_image.mp ht
  refine le_trans ?_ (le_max' (sums H hw X hq D m₁ m₂) _ (mem_insert_of_mem
    (mem_image_of_mem (charges H hw X hq D m₁ m₂) hmem)))
  apply max_le_max le_rfl
  exact sum_le_sum fun i hi => sum_le_sum fun d hd => amount_le he s hm hi hd hx hX m₁ m₂ t

theorem original_spectral (L : Foundations43) (A : Arithmetic47) (R : References42)
    {base B η : ℝ} (hb : 0 < base) (hd : 0 < η) (φ : ℝ → ℝ)
    (flat : ∀ y, |y - 1/2| ≤ η → φ y = 1/2) (D : ℕ) :
    ∀ᶠ H in atTop, ∀ X, H ≤ X → X < 2*H → ∀ W, ∀ hw : 0 < W, ∀ m₁ m₂,
      ∀ (mask : ℕ → ℝ) (bad : ℕ → Prop) [DecidablePred bad], (∀ q, |mask q| ≤ 1) →
      |original H X (moduli H X B) (coeff mask bad) (singular base X) φ| ≤
        36*totalPrice H hw X (moduli_gt H X B) D m₁ m₂*(logScale H)^2/(base*H) := by
  filter_upwards [original49 (B:=B) hb hd φ flat,run L A R D,small B] with H ht he hs
  intro X hx hX W hw m₁ m₂ mask bad inst hmask
  apply (ht X hx hX W hw D mask bad hmask).trans
  have hthin : ∀ q ∈ moduli H X B, Thin H B q := fun _ h => (mem_filter.mp h).2.1
  have hp := price_le (hw:=hw) (hq:=moduli_gt H X B) he hs hthin hx hX m₁ m₂
  gcongr
end MX49
