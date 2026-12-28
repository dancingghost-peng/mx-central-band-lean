import MX
import Window48
import Removed48
open Finset
noncomputable section
namespace MX48
open MX MX19
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

open Filter
variable {H W X D : ℕ} {Q : Finset ℕ}
def fees (H : ℕ) (hw : 0 < W) (X D : ℕ) (hq : ∀ q ∈ Q, 1 < q) (t : ℕ) :=
  max (debit (table H hw) X t Q) (charge H hw X t D hq)
def values (H : ℕ) (hw : 0 < W) (X D : ℕ) (hq : ∀ q ∈ Q, 1 < q) :=
  insert 0 ((Icc (H/3) (H/2)).image (fees H hw X D hq))
def price (H : ℕ) (hw : 0 < W) (X D : ℕ) (hq : ∀ q ∈ Q, 1 < q) :=
  (values H hw X D hq).max' (insert_nonempty ..)
theorem pn (H : ℕ) (hw : 0 < W) (X D : ℕ) (hq : ∀ q ∈ Q, 1 < q) :
    0 ≤ price H hw X D hq := le_max' _ _ (mem_insert_self ..)
theorem bp (hh : 6 ≤ H) : 0 < budget H := by
  have hpos : 6 ≤ (H:ℝ) := by exact_mod_cast hh
  have hl : 0 < logScale H := Real.log_pos (by linarith)
  unfold budget saving
  positivity
theorem calculated (hw : 0 < W) (hh : 6 ≤ H) (hx : H ≤ X)
    (D : ℕ) (hq : ∀ q ∈ Q, 1 < q) (hcop : ∀ q ∈ Q, X.Coprime q) :
    AnalyticData H X Q (price H hw X D hq / budget H) := by
  have upper (t : ℕ) (hl : H/3 ≤ t) (ht : t ≤ H/2) :
      fees H hw X D hq t ≤ (price H hw X D hq / budget H)*budget H := by
    rw [div_mul_cancel₀ _ (bp hh).ne']
    exact le_max' (values H hw X D hq) _
      (mem_insert_of_mem (mem_image_of_mem _ (mem_Icc.mpr ⟨hl,ht⟩)))
  refine ⟨table H hw,?_,?_⟩
  · intro t hl ht
    exact ⟨removed _ (by omega) ((le_max_left ..).trans (upper t hl ht))⟩
  · intro t hl ht
    exact ⟨partition (D:=D) hw ht (by omega) hq hcop ((le_max_right ..).trans (upper t hl ht))⟩
theorem finite48 (hw : 0 < W) (hh : 6 ≤ H) (hx : H ≤ X) (hX : X < 2*H)
    (D : ℕ) (hq : ∀ q ∈ Q, 1 < q) (hcop : ∀ q ∈ Q, X.Coprime q)
    {base : ℝ} (hb : 0 < base) {w : ℕ → ℝ} (hbw : ∀ q ∈ Q, |w q| ≤ 1) :
    |central H X Q w (singular base X)| ≤ 36*price H hw X D hq*(logScale H)^2/(base*H) := by
  obtain ⟨s,early',late⟩ := calculated hw hh hx D hq hcop
  have hc := div_nonneg (pn H hw X D hq) (bp hh).le
  apply (central_bound hh hx hX hb (singular_floor hb X) hc (assemble s early' late) hbw).trans
  have hpos : 6 ≤ (H:ℝ) := by exact_mod_cast hh
  have hl : 0 < logScale H := Real.log_pos (by linarith)
  have hu : 0 < saving H := Real.rpow_pos_of_pos hl _
  unfold budget
  exact le_of_eq (by field_simp)
def moduli (H X : ℕ) (B : ℝ) :=
  (Icc 2 H).filter fun q => Thin H B q ∧ X.Coprime q ∧ ∀ p : ℕ, p.Prime → ¬ p^3 ∣ q
theorem moduli_gt (H X : ℕ) (B : ℝ) : ∀ q ∈ moduli H X B, 1 < q :=
  fun _ h => (mem_Icc.mp (mem_filter.mp h).1).1
theorem original48 {base B δ : ℝ} (hb : 0 < base) (hd : 0 < δ) (φ : ℝ → ℝ)
    (flat : ∀ y, |y - 1/2| ≤ δ → φ y = 1/2) :
    ∀ᶠ H in atTop, ∀ X, H ≤ X → X < 2*H → ∀ W, ∀ hw : 0 < W, ∀ D,
      ∀ (mask : ℕ → ℝ) (bad : ℕ → Prop) [DecidablePred bad], (∀ q, |mask q| ≤ 1) →
      |original H X (moduli H X B) (coeff mask bad) (singular base X) φ| ≤
        36*price H hw X D (moduli_gt H X B)*(logScale H)^2/(base*H) := by
  filter_upwards [eventually_ge_atTop 6, plateau_margin B hd] with H hh hm
  intro X hx hX W hw D mask bad inst hmask
  rw [plateau_eq hh hx hX _ φ hd flat (fun q h => (mem_filter.mp h).2.1) hm]
  exact finite48 hw hh hx hX D _ (fun q h => (mem_filter.mp h).2.2.1) hb
    (fun q _ => coeff_bound mask bad hmask q)
end MX48
