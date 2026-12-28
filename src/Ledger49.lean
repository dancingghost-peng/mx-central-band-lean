import Apply49
import Bands49
import Plan49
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

variable {D U : ℕ}
def ledger (H i : ℕ) (hw : 0 < W) (X : ℕ) (κ : Key) (hq : ∀ q ∈ Q, 1 < q)
    (d D U : ℕ) (n : ℕ → ℕ → ℕ) (m : ℕ) (b : ℝ) (r : ℤ) (j v : ℕ) : ℝ :=
  if hp : Pair H i X (radius H i d D) U j v r then
    ∑ e ∈ tags U j v, if he : e ∈ tags U j v then
      (Tile.mk hp he).fee d (n j v) m b else 0
  else (paid (cover H i hw X κ hq d) (radius H i d D) U r j v).re

def Fits (H i : ℕ) (hw : 0 < W) (X : ℕ) (κ : Key) (hq : ∀ q ∈ Q, 1 < q)
    (d D U : ℕ) (n : ℕ → ℕ → ℕ) (b : ℝ) : Prop :=
  ∀ r ∈ (records (cover H i hw X κ hq d) (radius H i d D)).image Rec.r,
    ∀ j ∈ shortAxis (cell H i hw X κ), ∀ v ∈ shortAxis (cell H i hw X κ),
      Pair H i X (radius H i d D) U j v r → Nonempty (Lengths H i X d U j v (n j v) r b)

theorem reduced (he : Tile.Uniform H D) (hd : 4 ≤ (Qs d).n) (hu : 0 < U)
    (hn : narrow H i d) {n : ℕ → ℕ → ℕ} {b : ℝ} (ht : Fits H i hw X κ hq d D U n b)
    (m₁ m₂ : ℕ) :
    let h := cover H i hw X κ hq d
    let R := radius H i d D
    let a := (MX49.plan H i hw X D hq d).a κ
    let T := shortAxis (cell H i hw X κ)
    enlarged h (M H i).test X R a.T a.W ≤
      2*(∑ r ∈ (records h R).image Rec.r, ∑ j ∈ T, ∑ v ∈ T,
         ledger H i hw X κ hq d D U n m₂ b r j v) +
      2*(∑ t ∈ a.T, a.W t * (truncFee h (M H i).test R t m₁ U)^2) := by
  rw [chosen_window H i hw X D hq d κ hn]
  intro h R a T
  apply (enlarged_to_shells (hw:=hw) (X:=X) (κ:=κ) (hq:=hq) (R:=R) hn hu m₁).trans
  apply add_le_add_left
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  simp only [Complex.re_sum]
  apply sum_le_sum
  intro r hr
  apply sum_le_sum
  intro j hj
  apply sum_le_sum
  intro v hv
  unfold ledger
  split
  · rename_i hp
    obtain ⟨p⟩ := ht r hr j hj v hv hp
    have hr' : r.natAbs*(Qs d).n ≤ 8*(N H i).n := by
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hr
      exact (rec_info hx).2.1
    rw [paid_exact,Complex.re_sum]
    apply sum_le_sum
    intro e hg
    rw [dif_pos hg]
    exact (Complex.re_le_norm _).trans (he i X hw κ hq d hd ⟨hp,hg⟩ hr' p m₂)
  · exact le_rfl

theorem run (L : Foundations43) (A : Arithmetic47) (R : References42) (D : ℕ) :
    ∀ᶠ H : ℕ in atTop, Tile.Uniform H D := Tile.universal L A R bands49 D
end MX49
