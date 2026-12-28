import Finite48
import Guard49
open Finset Filter
noncomputable section
namespace MX49
open MX MX19 MX18 MX48
open scoped Classical ContDiff
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
variable {H W X i d : ℕ} {Q : Finset ℕ}
def plan (H i : ℕ) (hw : 0 < W) (X D : ℕ) (hq : ∀ q ∈ Q, 1 < q) (d : ℕ) :
    Plan (lab H i) hw X (band Q d) where
  c k := cover H i hw X k hq d
  p _ := (M H i).test
  hp _ := smooth hq
  R _ := radius H i d D
  a k := if hn : narrow H i d then guarded H i hw X k hq d _ hn else outer _

theorem chosen_window (H i : ℕ) (hw : 0 < W) (X D : ℕ) (hq : ∀ q ∈ Q, 1 < q)
    (d : ℕ) (k : Key) (hn : narrow H i d) :
    (plan H i hw X D hq d).a k = guarded H i hw X k hq d (radius H i d D) hn := by
  simp only [plan]
  exact dif_pos hn
def bill (H i : ℕ) (hw : 0 < W) (X t D : ℕ) (hq : ∀ q ∈ Q, 1 < q) :=
  ∑ d ∈ bands Q, (plan H i hw X D hq d).amount t
def charge (H : ℕ) (hw : 0 < W) (X t D : ℕ) (hq : ∀ q ∈ Q, 1 < q) :=
  ∑ i ∈ indices H, bill H i hw X t D hq
variable {t D : ℕ}
def partition (hw : 0 < W) (ht : t ≤ H/2) (hx : t < X) (hq : ∀ q ∈ Q, 1 < q)
    (hcop : ∀ q ∈ Q, X.Coprime q) {C : ℝ} (hc : charge H hw X t D hq ≤ C*budget H) :
    Partition (table H hw) X t Q C where
  I := indices H
  b := part H hw
  disjoint := distinct H hw
  cover := rfl
  cost := fun i => bill H i hw X t D hq
  estimates i _ := Piece.planned _ (inj (σ H i)) (preserve _) rfl _ _ (bands_dis Q) (bands_eq Q)
    (plan H i hw X D hq) ht hx (fun q h => ⟨hq q h,hcop q h⟩)
  total := hc
def fees (H : ℕ) (hw : 0 < W) (X D : ℕ) (hq : ∀ q ∈ Q, 1 < q) (t : ℕ) :=
  max (debit (table H hw) X t Q) (charge H hw X t D hq)
def values (H : ℕ) (hw : 0 < W) (X D : ℕ) (hq : ∀ q ∈ Q, 1 < q) :=
  insert 0 ((Icc (H/3) (H/2)).image (fees H hw X D hq))
def price (H : ℕ) (hw : 0 < W) (X D : ℕ) (hq : ∀ q ∈ Q, 1 < q) :=
  (values H hw X D hq).max' (insert_nonempty ..)
theorem pn (H : ℕ) (hw : 0 < W) (X D : ℕ) (hq : ∀ q ∈ Q, 1 < q) :
    0 ≤ price H hw X D hq := le_max' _ _ (mem_insert_self ..)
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
theorem finite49 (hw : 0 < W) (hh : 6 ≤ H) (hx : H ≤ X) (hX : X < 2*H)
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
theorem original49 {base B δ : ℝ} (hb : 0 < base) (hd : 0 < δ) (φ : ℝ → ℝ)
    (flat : ∀ y, |y - 1/2| ≤ δ → φ y = 1/2) :
    ∀ᶠ H in atTop, ∀ X, H ≤ X → X < 2*H → ∀ W, ∀ hw : 0 < W, ∀ D,
      ∀ (mask : ℕ → ℝ) (bad : ℕ → Prop) [DecidablePred bad], (∀ q, |mask q| ≤ 1) →
      |original H X (moduli H X B) (coeff mask bad) (singular base X) φ| ≤
        36*price H hw X D (moduli_gt H X B)*(logScale H)^2/(base*H) := by
  filter_upwards [eventually_ge_atTop 6, plateau_margin B hd] with H hh hm
  intro X hx hX W hw D mask bad inst hmask
  rw [plateau_eq hh hx hX _ φ hd flat (fun q h => (mem_filter.mp h).2.1) hm]
  exact finite49 hw hh hx hX D _ (fun q h => (mem_filter.mp h).2.2.1) hb
    (fun q _ => coeff_bound mask bad hmask q)
end MX49
