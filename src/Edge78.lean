import Tri78
open Finset Filter
noncomputable section
namespace MX78
open MX MX19 MX19.Estimate MX19.Estimate.Spec
open MX48 (tile low high Ax oriented Perm moduli bands band)
open MX55 (active55 size)
open MX72 (keep Central)
open Real
open scoped FourierTransform Classical ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 20000
variable {H d X M N k j D p r t n m l u q v Y R Z w y z W : ℕ}
variable {e : Ax} {x : Four} {B : ℝ} {P Q : Finset ℕ}
open MX77 (m0 n0 J bigAt colsAt freeCost y0 d0 breadth admissible)
open MX48 (cut rough)
variable {A : Finset Four} {a b : Four}
variable {K : ℝ} {z : Row} {i : ℕ}

def cell (K : ℝ) (p : ℕ) := ⌊K*log p⌋₊
def bucket (H X : ℕ) (K : ℝ) (i : ℕ) :=
  (primes H X).filter fun p => cell K p = i
def complete (H X t : ℕ) (e : Ax) (z : Row) (K : ℝ) (i : ℕ) :=
  ∀ p ∈ bucket H X K i, eligible H X t e z p
def edge (H X t : ℕ) (e : Ax) (z : Row) (K : ℝ) :=
  (inside H X t e z).filter (fun p => ¬ complete H X t e z K (cell K p))

theorem monotone_cell (hk : 0 < K) {a b : ℕ} (ha : 0<a) (hab : a ≤ b) :
    cell K a ≤ cell K b :=
  Nat.floor_mono (mul_le_mul_of_nonneg_left
    (log_le_log (by positivity) (Nat.cast_le.mpr hab)) hk.le)

theorem ends (hk : 0<K) (hp : p ∈ edge H X t e z K)
    (hn : (inside H X t e z).Nonempty) :
    cell K p = cell K ((inside H X t e z).min' hn) ∨
    cell K p = cell K ((inside H X t e z).max' hn) := by
  obtain ⟨hi,he⟩ := mem_filter.mp hp
  let I := inside H X t e z
  have hlo : I.min' hn ∈ I := min'_mem _ _
  have hhi : I.max' hn ∈ I := max'_mem _ _
  have pp (n : ℕ) (h : n ∈ I) : 0<n :=
    (mem_filter.mp (mem_filter.mp h).1).2.1.pos
  have hl := monotone_cell hk (pp _ hlo) (min'_le I p hi)
  have hu := monotone_cell hk (pp p hi) (le_max' I p hi)
  by_contra! hc
  apply he
  intro q hq
  obtain ⟨hq,hc'⟩ := mem_filter.mp hq
  have hq' := (mem_filter.mp hq).2.1.pos
  apply convex (mem_filter.mp hlo).2 (mem_filter.mp hhi).2
  · by_contra! h
    exact hc.1 (le_antisymm (hc' ▸ monotone_cell hk hq' h.le) hl)
  by_contra! h
  have ht := monotone_cell hk (pp _ hhi) h.le
  rw [hc'] at ht
  exact hc.2 (le_antisymm hu ht)

theorem spread (hk : 0<K) (hp : 0<p) (hq : 0<q) (he : cell K p = cell K q) :
    K*((q:ℝ)-p) ≤ q := by
  have hp' : 0 < (p:ℝ) := by positivity
  have hq' : 0 < (q:ℝ) := by positivity
  have h1 : (cell K p:ℝ) ≤ K*log p := Nat.floor_le
    (mul_nonneg hk.le (log_nonneg (by exact_mod_cast hp : (1:ℝ) ≤ p)))
  have h2 : K*log q < (cell K q:ℝ)+1 := Nat.lt_floor_add_one _
  rw [←he] at h2
  have h3 := log_le_sub_one_of_pos (div_pos hp' hq')
  rw [log_div hp'.ne' hq'.ne'] at h3
  have h4 := mul_le_mul_of_nonneg_right h3 hq'.le
  rw [sub_mul,sub_mul,div_mul_cancel₀ _ hq'.ne',one_mul] at h4
  linarith [mul_le_mul_of_nonneg_left h4 hk.le,
    mul_le_mul_of_nonneg_left (show K*log q ≤ K*log p+1 by linarith) hq'.le]
end MX78
