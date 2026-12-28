import Geo49
import Prices49
open Finset Filter
noncomputable section
namespace MX49
open MX MX19 MX18 MX48
open scoped Classical ContDiff
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
variable {H i X R U j v : ℕ} {r : ℤ} {e : ℤ × ℕ}
open MX19.Estimate MX19.Estimate.Spec MX19.Bands23 MX19.Track23
open Real
namespace Tile
variable (a : Tile H i X R U j v r e) {d n m : ℕ} {b : ℝ}

def data (p : Lengths H i X d U j v n r b) (h : ready H) (A : Bands23)
    (hm : m ≤ n) (neg : Bool) :
    Data H ((a.track d).chart A (a.windows d n) m neg) A.band.dual mother lampTest 400 b where
  J := MX49.J H i
  B₀ := C H i j v ^ 2/X
  F₀ := 1
  Z := 2^e.2
  K₀ := (K H i).n
  size := a.price p hm
  hx := p.hX
  hj := Nat.cast_pos.mpr a.Jpos
  hJ := by
    change ((J H i:ℝ))^2 ≤ 2*((j*v:ℕ):ℝ)
    exact_mod_cast a.Jbound.trans (show j*v ≤ 2*(j*v) by omega)
  hr := by
    have hh : 1 ≤ (H:ℝ) := by exact_mod_cast (show 1 ≤ H by have := p.hh; omega)
    have hs := one_le_rpow hh (show 0 ≤ δ/3 by unfold δ; norm_num)
    rw [mul_one]
    exact le_mul_of_one_le_left (by positivity) hs
  cut := cutoff (center X (2^e.2) (2^m) (C H i j v))
  geo := fun _ hs => a.geo p A hm hs
  loc := fun s _ _ hl _ hu => a.locate p s hl hu
  shift := ⟨-log (C H i j v),fun u => by rw [← sub_eq_add_neg]; rfl⟩
  dual := rfl
  sign := by
    change (if neg then -e.1 else e.1) = 1 ∨ (if neg then -e.1 else e.1) = -1
    rcases a.sign with h|h <;> simp [h]
  p := mask (center X (2^e.2) (2^m) (C H i j v))
  fit := a.fit p h hm
  tr := ⟨-log (center X (2^e.2) (2^m) (C H i j v)),fun u => by rw [← sub_eq_add_neg]; rfl⟩
  raw := fun x => by rw [cutoff,log_exp]
  small := p.small
end Tile
end MX49
