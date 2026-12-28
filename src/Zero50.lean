import Column50
import End49
open Finset Filter
noncomputable section
namespace MX50
open MX MX18 MX19 MX19.Estimate MX48 MX49
open scoped FourierTransform ContDiff Classical
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 18000
variable {H i X d R U j v : ℕ} {r : ℤ} {e : ℤ × ℕ}

def ks (H i : ℕ) (r : ℤ) := (K H i).span.filter (fun k => k.Coprime r.natAbs)
theorem span {k : ℕ} (hk : k ∈ ks H i r) :
    (0 < k ∧ k ≤ 5*(K H i).n) ∧ (K H i).n ≤ 2*k := by
  have := (K H i).pos
  obtain ⟨hl,hu⟩ := mem_Icc.mp (mem_filter.mp hk).1
  omega
def physical (H i X d j v : ℕ) (r : ℤ) (x : ℤ × ℤ) (k : ℕ) :=
  (normalized H i X d j v r).test x.1 x.2 (Real.log (k*(j*v):ℕ))
def sign (X j v : ℕ) (x : ℤ × ℤ) := -(X:ℤ)*Δ j v x
def item (H i X d j v : ℕ) (r : ℤ) (x : ℤ × ℤ) :=
  MX50.term (Qs d).n (physical H i X d j v r x) (fun k => ((K H i).val k:ℂ))
    (j*v) (sign X j v x)
def line (H i X d j v : ℕ) (r : ℤ) (x : ℤ × ℤ) :=
  ∑ k ∈ ks H i r, item H i X d j v r x k
theorem col_fix (x : ℤ × ℤ) (hd : 4 ≤ (Qs d).n) (hp : 0 < j*v) :
    ∑ k ∈ ks H i r, ‖item H i X d j v r x k‖ ≤
      1000*(Qs d).n/(((K H i).n:ℝ)*(j*v:ℕ)) *
        ∑ k ∈ ks H i r, ‖signedKl (sign X j v x) 0 (k*(j*v))‖ :=
  column_cauchy hp (K H i).pos (fun _ h => (span h).2) (fun _ _ => shape_le _ _)
    (fun _ _ => raw_mass hd _ _ _ _ _)
theorem col_same (x : ℤ × ℤ) (hd : 4 ≤ (Qs d).n) (hp : 0 < j*v) :
    ∑ k ∈ ks H i r, ‖item H i X d j v r x k‖ ≤
      2500*(Qs d).n*(K H i).n :=
  col_triv hp (fun _ h => (span h).1) (fun _ _ => shape_le _ _) (fun _ _ => raw_mass hd _ _ _ _ _)

theorem col_sharp (x : ℤ × ℤ) (hd : 4 ≤ (Qs d).n) (hp : 0 < j*v)
    (hz : 0 < (sign X j v x).natAbs) (hc : (j*v).Coprime (sign X j v x).natAbs) :
    ∑ k ∈ ks H i r, ‖item H i X d j v r x k‖ ≤
      5000*(Qs d).n*(sign X j v x).natAbs.divisors.card / ((j*v:ℕ):ℝ) := by
  apply (col_fix x hd hp).trans
  have hk := (K H i).pos
  apply (mul_le_mul_of_nonneg_left
    (ram_sum (ks H i r) (fun k h => (span h).1) hp hz hc) (by positivity :
      0 ≤ 1000*(Qs d).n/(((K H i).n:ℝ)*(j*v:ℕ)))).trans
  rw [Nat.cast_mul 5]
  have hj : 0 < j := Nat.pos_of_ne_zero fun h => by simp [h] at hp
  have hv : 0 < v := Nat.pos_of_ne_zero fun h => by simp [h] at hp
  push_cast
  apply le_of_eq
  field_simp
  ring

theorem col_any (x : ℤ × ℤ) (hd : 4 ≤ (Qs d).n) (hp : 0 < j*v)
    (hz : 0 < (sign X j v x).natAbs) :
    ∑ k ∈ ks H i r, ‖item H i X d j v r x k‖ ≤
      5000*(Qs d).n*(sign X j v x).natAbs.divisors.card := by
  apply (col_fix x hd hp).trans
  have hk := (K H i).pos
  apply (mul_le_mul_of_nonneg_left
    (ram_any (ks H i r) (fun k h => (span h).1) hp hz) (by positivity :
      0 ≤ 1000*(Qs d).n/(((K H i).n:ℝ)*(j*v:ℕ)))).trans
  rw [Nat.cast_mul 5]
  have hj : 0 < j := Nat.pos_of_ne_zero fun h => by simp [h] at hp
  have hv : 0 < v := Nat.pos_of_ne_zero fun h => by simp [h] at hp
  push_cast
  apply le_of_eq
  field_simp
  ring

def mode (a : Tile H i X R U j v r e) (d : ℕ) :=
  Track23.total (b:=a.strip d) (fun l k => (a.track d).coeff l k 0)
theorem mode_eq (a : Tile H i X R U j v r e) (d : ℕ) :
    mode a d = ∑ x ∈ shell U j v e, line H i X d j v r x := by
  rw [(a.bin d).sum]
  unfold mode Track23.total
  apply sum_congr rfl
  intro l _
  rw [line,ks,sum_filter]
  apply sum_congr rfl
  intro k hk
  have hp : 0 < (a.strip d).P := Nat.lt_trans Nat.zero_lt_one a.positive
  rw [show (a.strip d).φ.f (Real.log (k*(a.strip d).P:ℕ)) = ((K H i).val k:ℂ) from
    phi_value _ hp ((a.strip d).hk k hk)]
  unfold Track23.coeff
  change (if k.Coprime r.natAbs then _ * dual23 _ (k*j) v _ _ 0 else 0) = _
  rw [dual_at_zero]
  rfl
end MX50
