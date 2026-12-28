import Data49
import Samples49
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

open MeasureTheory
namespace Tile
variable {H i X R U j v : ℕ} {r : ℤ} {e : ℤ × ℕ}

def fee (a : Tile H i X R U j v r e) (d n m : ℕ) (b : ℝ) :=
  let t := a.track d
  ((M H i).n / ((Qs d).n:ℝ))^2 * (t.remainder n m +
    (‖total (b:=a.strip d) (fun l k => t.coeff l k 0)‖ +
      ((n:ℝ)+1)*(24*(Qs d).n*(H:ℝ)^(b-1/125))))

def Uniform (H D : ℕ) : Prop :=
  ∀ {Q : Finset ℕ} (i X : ℕ) {W : ℕ} (hw : 0 < W) (k : Key) (hq : ∀ q ∈ Q, 1 < q)
    (d : ℕ), 4 ≤ (Qs d).n →
  ∀ {r : ℤ} {U j v : ℕ} {e : ℤ × ℕ} (a : Tile H i X (radius H i d D) U j v r e),
    r.natAbs*(Qs d).n ≤ 8*(N H i).n →
  ∀ {b : ℝ} {n : ℕ}, Lengths H i X d U j v n r b → ∀ m : ℕ,
    ‖chunk (cover H i hw X k hq d) (M H i).test X (radius H i d D)
      (N H i) (K H i) r j v (shell U j v e)‖ ≤ a.fee d n m b

theorem universal (L : Foundations43) (A : Arithmetic47) (R : References42)
    (bands : Bands23) (D : ℕ) : ∀ᶠ H : ℕ in atTop, Uniform H D := by
  filter_upwards [normalized_bin48 L A R mother lampTest 400 (by norm_num) fixed bands,
    room,gradual D] with H est ht hslow
  intro Q i X W hw k hq d hd r U j v e a hr b n p m
  have hv := motion a p hr hslow.2.1 hslow.2.2
  rw [a.actual d]
  exact est i hw k hq d hd (a.track d) (a.bin d) (a.windows d n) rfl D a.far
    (a.bin d).index n m (sides_out n) b (Qs d).n (Nat.cast_nonneg _)
    (fun _ hh neg => a.data p ht bands (Nat.le_of_lt_succ (mem_range.mp hh)) neg)
    (fun _ he neg => a.samples bands neg hd p (Nat.le_of_lt_succ (mem_range.mp he)) hv hslow.1)
end Tile
end MX49
