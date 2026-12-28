import Harm77
import Main77
open Finset Filter
noncomputable section
namespace MX77
open MX MX19 MX19.Estimate MX19.Estimate.Spec
open MX48 (tile low high Ax oriented Perm moduli bands band)
open MX55 (active55 size)
open MX72 (keep D Central)
open Real
open scoped FourierTransform Classical ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 20000
variable {H d X M N k j U p r t n m l u q v Y R Z w y z W : ℕ}
variable {e : Ax} {x : Four} {B : ℝ} {P Q : Finset ℕ}

open MX53 (Room)
open MX73 (allowed primes prime_recip union_upper goodV mods cost gp supp main)
open MX72 (okP)
open MX48 (cut)
def liftD (H X t : ℕ) (B : ℝ) (d p : ℕ) :=
  ∑ e ∈ centralTags H B, |D H X t (d*p) e - D H X t d e/p|

def changes (H X t : ℕ) (B : ℝ) (l u R Z : ℕ) :=
  ∑ d ∈ allowed X l u R Z, ∑ p ∈ primes X d R Z, liftD H X t B d p

def old (H X t : ℕ) (B : ℝ) (l u R Z : ℕ) :=
  ∑ d ∈ allowed X l u R Z, table H X t B d

theorem crude {p : ℕ} (H X t : ℕ) (B : ℝ) (d : ℕ) :
    table H X t B (d*p) ≤ liftD H X t B d p + table H X t B d/p := by
  rw [table,liftD,table,sum_div,←sum_add_distrib]
  apply sum_le_sum
  intro e _
  have h := abs_sub_abs_le_abs_sub (D H X t (d*p) e) (D H X t d e/p)
  rw [abs_div,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) p)] at h
  linarith

theorem from_smaller (H X t : ℕ) (B : ℝ) (hr : 0 < R) (l u Z : ℕ) :
    (∑ w ∈ MX73.index X l u R Z, table H X t B w) ≤
      changes H X t B l u R Z + (1+log Z)*old H X t B l u R Z := by
  unfold changes old
  rw [mul_sum,←sum_add_distrib]
  apply le_trans (b:=∑ d ∈ allowed X l u R Z,
      ∑ w ∈ (primes X d R Z).image (fun p => d*p), table H X t B w)
  · exact union_upper _ _ _ (fun _ => nt ..)
  apply sum_le_sum
  intro d hd
  have hu := (mem_filter.mp hd).2.1
  rw [sum_image (fun x _ y _ h => Nat.eq_of_mul_eq_mul_left hu h)]
  apply le_trans (b:=∑ p ∈ primes X d R Z, (liftD H X t B d p + table H X t B d / p))
  · exact sum_le_sum fun _ _ => crude .. 
  rw [sum_add_distrib]
  apply add_le_add_right
  apply le_trans _ (mul_le_mul_of_nonneg_right (prime_recip hr X d Z) (nt ..))
  rw [sum_mul]
  exact le_of_eq (sum_congr rfl fun p _ => by ring)

def price (H X t : ℕ) (B : ℝ) (l u R Z : ℕ) :=
  changes H X t B l u R Z + (1+log Z)*old H X t B l u R Z

theorem reduced (a : Room H) (hx : H ≤ X) (hu : X < 2*H) (ht : t ≤ H/2)
    (hl : 0 < l) (hw : 1 ≤ W) (hwr : W < R) (hU : u*W^(2*k) ≤ H)
    (hp : ∀ p ∈ P, p.Prime ∧ p ≤ W ∧ ¬p ∣ X) (B : ℝ) :
    leftover H X t B (goodV X l u R Z) P k ≤
      √(price H X t B l (u*W^(2*k)) R Z * cost H) := by
  have hr : 0 < R := by omega
  apply (recover a hx hu ht B (gp hl) (fun p h => (hp p h).1)
    (MX73.admissible hl hw hU hp)).trans
  apply Real.sqrt_le_sqrt
  have hb := MX53.bp
  apply mul_le_mul_of_nonneg_right _ (by unfold cost;positivity)
  apply le_trans _ (from_smaller H X t B hr l _ Z)
  exact sum_le_sum_of_subset_of_nonneg (supp hl hr hw hwr hp) fun _ _ _ => nt ..

theorem table73 (a : Room H) (hx : H ≤ X) (hu : X < 2*H) (ht : t ≤ H/2)
    (hl : 0 < l) (hw : 1 ≤ W) (hwr : W < R) (hU : u*W^(2*k) ≤ H)
    (hwc : (W:ℝ) ≤ cut H) (hp : ∀ p ∈ P, p.Prime ∧ p ≤ W ∧ ¬p ∣ X)
    (B : ℝ) (Q : Finset ℕ) :
    (∑ e ∈ centralTags H B, MX72.count H X t e P Q (goodV X l u R Z)) ≤
      main H B P (goodV X l u R Z) k +
        √(price H X t B l (u*W^(2*k)) R Z * cost H) := by
  have hg : okP H X P := fun p h => ⟨(hp p h).1,
    (Nat.cast_le.mpr (hp p h).2.1).trans hwc,(hp p h).2.2⟩
  apply (middle a ht hx hg (gp hl) Q k B).trans
  exact add_le_add_right (reduced a hx hu ht hl hw hwr hU hp B) _


end MX77
