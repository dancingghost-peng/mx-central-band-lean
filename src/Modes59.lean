import Integral59
import Actual59
import Sign23
open Finset Filter
noncomputable section
namespace MX59
open MX MX18 MX19 MX19.Estimate MX19.Estimate.Spec MX58
open scoped FourierTransform ContDiff Classical SchwartzMap
open Real MeasureTheory FourierTransform
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 18000

open MX49
variable {H : ℕ} {δ Y L : ℝ}

def direction (neg : Bool) (n : ℤ) := if neg then -n else n

theorem opposite_freq (neg : Bool) (p : Test) {k P : ℕ} (hk : 0 < k) (hp : 0 < P)
    (hy : 0 < Y) (σ : ℝ) (u n l : ℤ) :
    MX49.orient neg (freq p Y σ k P u (direction neg n) (direction neg l)) =
      freq (orientTest neg p) Y σ k P u n l := by
  cases neg
  · rfl
  change star (freq p Y σ k P u (-n) (-l)) = freq p.dual Y σ k P u n l
  rw [←dual_eq p hy hk hp,reverse_dual,neg_neg]
  have ht : (pulled p (k*σ) hy).dual = pulled p.dual (k*σ) hy := by rfl
  rw [ht,dual_eq p.dual hy hk hp]

def col (P : ℕ) (σ : ℝ) (u : ℤ) (l : ℕ) := star (MX59.move P σ u l)
theorem col_one (P : ℕ) (σ : ℝ) (u : ℤ) (l : ℕ) : ‖col P σ u l‖ = 1 := by
  rw [col,norm_star];exact Circle.norm_coe _

variable (r : Box H δ)
def Box.num (r : Box H δ) (x : Pair) (c : ℕ) :=
  r.sg * ((r.A * label r.a r.b r.j r.U x : ℕ):ℤ) * Nat.gcdA r.B c

/-- Nonzero frequency portion after the first Möbius expansion.
Each summand uses the literal Poisson frequency, including the translation. -/
def Box.modes (r : Box H δ) (neg : Bool) (p : Pair → Ax) (Y σ : ℝ) (u : ℤ) :=
  ∑ x ∈ r.E, ∑ l ∈ r.S, ∑ c ∈ r.C,
    if 0 < c ∧ r.W ∣ c ∧ c.Coprime r.B then
      (phi r.K r.P).f (log c) * MX49.orient neg
        (freq ((p x).test (c/r.scale)) Y σ (c/r.P) r.P u
          (direction neg (r.num x c)) (direction neg l))
    else 0

theorem match_modes (neg : Bool) (p : Pair → Ax) (hy : 0 < Y) (σ : ℝ) (u : ℤ) :
    r.modes neg p Y σ u = (Y:ℂ) * r.val (col r.P σ u) (r.transformed neg p Y) := by
  unfold Box.modes Box.val integralBox
  simp only [mul_sum]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro l _
  apply sum_congr rfl
  intro c _
  unfold entry
  by_cases h : 0 < c ∧ r.W ∣ c
  · by_cases hb : c.Coprime r.B
    · have hd := r.size.base.trans h.2
      have he := Nat.div_mul_cancel hd
      have hp := r.size.toLevel.pp
      have hk : 0 < c/r.P := Nat.div_pos (Nat.le_of_dvd h.1 hd) hp
      rw [if_pos ⟨h.1,h.2,hb⟩,if_pos h,if_pos hb,opposite_freq _ _ hk hp hy,
        freq,he,col,star_star,Box.transformed,kreis,Box.num,Int.cast_natCast]
      ring
    simp [h.1,h.2,hb]
  · simp only [←and_assoc,h,false_and,ite_false,zero_mul,mul_zero]

end MX59
