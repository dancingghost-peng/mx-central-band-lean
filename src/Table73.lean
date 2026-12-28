import Reduce73
import Recover73
open Finset Filter
noncomputable section
namespace MX73
open MX MX19 MX19.Estimate 
open MX48 (moduli bands band oriented Perm undo preserve invert tile low cut rough)
open MX55 (active55 tileSum highTile activeTags size routeB routeT routeW sorted55 perm55)
open MX71 (fits hasSingle)
open scoped FourierTransform Classical
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
variable {H d X q n k j c t : ℕ} {e : MX48.Ax} {x : Four}

open MX72 (keep D centralTags pack okP err)
open MX53 (Room tau tn)
open Real
variable {P V Q : Finset ℕ} {v w : ℕ} {B : ℝ}

variable {l u R Z W : ℕ}

theorem admissible (hl : 0 < l) (hw : 1 ≤ W) (hU : u*W^(2*k) ≤ H)
    (hp : ∀ p ∈ P, p.Prime ∧ p ≤ W ∧ ¬p ∣ X) :
    mods (goodV X l u R Z) P k ⊆ Icc 1 H := by
  intro w hm
  refine mem_Icc.mpr ⟨positive (gp hl) (fun p h => (hp p h).1) hm,?_⟩
  obtain ⟨v,hv,S,hs,hk,rfl⟩ := repr hm
  exact (Nat.mul_le_mul (mem_Icc.mp (mem_filter.mp hv).1).2
    (grow hs hk (fun p h => ⟨(hp p h).1,(hp p h).2.1⟩) hw).2).trans hU

def price (H X t : ℕ) (B : ℝ) (l u R Z : ℕ) :=
  changes H X t B l u R Z + (1+log Z)*old H X t B l u R Z

theorem reduced (a : Room H) (hx : H ≤ X) (hu : X < 2*H) (ht : t ≤ H/2)
    (hl : 0 < l) (hw : 1 ≤ W) (hwr : W < R) (hU : u*W^(2*k) ≤ H)
    (hp : ∀ p ∈ P, p.Prime ∧ p ≤ W ∧ ¬p ∣ X) (B : ℝ) :
    leftover H X t B (goodV X l u R Z) P k ≤
      √(price H X t B l (u*W^(2*k)) R Z * cost H) := by
  have hr : 0 < R := by omega
  apply (recover a hx hu ht B (gp hl) (fun p h => (hp p h).1)
    (admissible hl hw hU hp)).trans
  apply Real.sqrt_le_sqrt
  have hb := MX53.bp
  apply mul_le_mul_of_nonneg_right _ (by unfold cost;positivity)
  apply le_trans _ (from_smaller H X t B hr l _ Z)
  exact sum_le_sum_of_subset_of_nonneg (supp hl hr hw hwr hp) fun _ _ _ => nt ..

open MX72 (C0 euler)
def main (H : ℕ) (B : ℝ) (P V : Finset ℕ) (k : ℕ) :=
  C0 H B * (∑ v ∈ V, (euler P v (-1) + euler P v 2 / 2^(2*k+1)))

theorem table73 (a : Room H) (hx : H ≤ X) (hu : X < 2*H) (ht : t ≤ H/2)
    (hl : 0 < l) (hw : 1 ≤ W) (hwr : W < R) (hU : u*W^(2*k) ≤ H)
    (hwc : (W:ℝ) ≤ cut H) (hp : ∀ p ∈ P, p.Prime ∧ p ≤ W ∧ ¬p ∣ X)
    (B : ℝ) (Q : Finset ℕ) :
    (∑ e ∈ centralTags H B, MX72.count H X t e P Q (goodV X l u R Z)) ≤
      main H B P (goodV X l u R Z) k +
        √(price H X t B l (u*W^(2*k)) R Z * cost H) := by
  have hg : okP H X P := fun p h => ⟨(hp p h).1,
    (Nat.cast_le.mpr (hp p h).2.1).trans hwc,(hp p h).2.2⟩
  apply (MX72.middle a ht hx hg (gp hl) Q k B).trans
  exact add_le_add_right (reduced a hx hu ht hl hw hwr hU hp B) _
end MX73
