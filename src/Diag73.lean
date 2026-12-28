import Rect73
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

namespace Shift
variable {A : Finset ℕ} {M N p r : ℕ}


variable {α : ℕ → ℂ}

theorem common_residue {m i j : ℕ} (hx : X.Coprime w)
    (hi : Nat.ModEq w (m*i) X) (hj : Nat.ModEq w (m*j) X) :
    Nat.ModEq w i j := by
  have h : (m*i).Coprime w := hi.gcd_eq.trans hx
  exact Nat.ModEq.cancel_left_of_coprime (Nat.coprime_mul_iff_left.mp h).1.symm (hi.trans hj.symm)

theorem inside (b : Block H M N A) (hw : 0 < w) (hx : X.Coprime w) (m : ℕ) :
    ((inputs A X m w).card:ℝ) ≤ 2*N/(w:ℝ)+1 := by
  have h := class_size (s:=inputs A X m w) (N:=2*N) hw
    (fun i hi => (mem_Icc.mp (b.size (mem_filter.mp hi).1)).2)
    (fun i hi j hj => common_residue hx (mem_filter.mp hi).2 (mem_filter.mp hj).2)
  simpa only [Nat.cast_mul,Nat.cast_ofNat] using h

def line (A : Finset ℕ) (α : ℕ → ℂ) (X m w : ℕ) :=
  ∑ n ∈ inputs A X m w, α n

def F (A : Finset ℕ) (α : ℕ → ℂ) (X d p m : ℕ) :=
  line A α X m (d*p) - line A α X m d / (p:ℂ)

def cap (M N w : ℕ) : ℝ :=
  (2*N/(w:ℝ)+1)*(MX53.B*(6*M*N/(w:ℝ)+1))

theorem line_sq (a : Room H) (b : Block H M N A) (hw : 0 < w) (hx : X.Coprime w)
    (ha : ∀ n ∈ A, ‖α n‖ ≤ 1) :
    (∑ m ∈ Icc 1 (3*M), ‖line A α X m w‖^2) ≤ cap M N w := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (rectangle a b X hw) (by positivity :
    (0:ℝ) ≤ 2*N/(w:ℝ)+1))
  rw [mul_sum]
  apply sum_le_sum
  intro m _
  have h : ‖line A α X m w‖ ≤ ((inputs A X m w).card:ℝ) := by
    apply (norm_sum_le ..).trans
    apply le_trans (b:=∑ _ ∈ inputs A X m w, (1:ℝ))
    · exact sum_le_sum fun n hn => ha n (mem_filter.mp hn).1
    simp
  rw [sq]
  exact mul_le_mul (h.trans (inside b hw hx m)) h (by positivity) (by positivity)

def diag (M : ℕ) (A : Finset ℕ) (α : ℕ → ℂ) (X d p : ℕ) :=
  ∑ m ∈ Icc 1 (3*M), ‖F A α X d p m‖^2

theorem diag_bound (a : Room H) (b : Block H M N A) (hd : 0 < d) (hp : 0 < p)
    (hx : X.Coprime (d*p)) (ha : ∀ n ∈ A, ‖α n‖ ≤ 1) :
    diag M A α X d p ≤ 2*cap M N (d*p) + 2*cap M N d / (p:ℝ)^2 := by
  apply le_trans (b:=∑ m ∈ Icc 1 (3*M),
    (2*‖line A α X m (d*p)‖^2+2*‖line A α X m d‖^2/(p:ℝ)^2))
  · apply sum_le_sum
    intro m _
    apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le ..) 2).trans
    rw [norm_div,Complex.norm_natCast, mul_div_assoc,← div_pow]
    nlinarith [sq_nonneg (‖line A α X m (d*p)‖ - ‖line A α X m d‖/(p:ℝ))]
  rw [sum_add_distrib,←sum_div,←mul_sum,←mul_sum]
  exact add_le_add (mul_le_mul_of_nonneg_left (line_sq a b (Nat.mul_pos hd hp) hx ha) (by norm_num))
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (line_sq a b hd (Nat.coprime_mul_iff_right.mp hx).1 ha) (by norm_num)) (by positivity))
end Shift
end MX73
