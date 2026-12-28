import Ratio82
open Finset Filter
noncomputable section
namespace MX83
open MX Real MX79
open MX80 MX81 MX82
open MeasureTheory
open scoped FourierTransform ComplexConjugate
open MX53 (tau tn)
open MX76 (Env slack76 environs)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
variable {H X M N m n p q r g t a b k s w v l u i j d : ℕ}
variable {P Q S : Finset ℕ} {G A B U : ℝ} {c f : ℕ → ℝ}
variable {x y z a₁ a₂ a₃ d₁ d₂ C C₀ ρ : ℝ}

/-- Exponents in millionths of a power of H. -/
def unitPow (H : ℕ) (a : ℝ) := (H:ℝ)^(a/1000000)
structure Mark (H : ℕ) (x a : ℝ) : Prop where
  room : 1 ≤ (H:ℝ)
  nn : 0 ≤ x
  bound : x ≤ unitPow H a

theorem Mark.pos (p : Mark H x a₁) : (0:ℝ)<H := zero_lt_one.trans_le p.room

theorem Mark.weaken (p : Mark H x a₁) (h : a₁ ≤ a₂) : Mark H x a₂ :=
  ⟨p.room,p.nn,p.bound.trans (Real.rpow_le_rpow_of_exponent_le p.room
    (div_le_div_of_nonneg_right h (by norm_num)))⟩
theorem Mark.smaller (p : Mark H x a₁) (hn : 0≤y) (h : y≤x) : Mark H y a₁ :=
  ⟨p.room,hn,h.trans p.bound⟩

theorem Mark.mul (p : Mark H x a₁) (q : Mark H y a₂) : Mark H (x*y) (a₁+a₂) := by
  refine ⟨p.room,mul_nonneg p.nn q.nn,?_⟩
  rw [unitPow,add_div,Real.rpow_add p.pos]
  exact mul_le_mul p.bound q.bound q.nn (p.nn.trans p.bound)
theorem Mark.pow (p : Mark H x a₁) (n : ℕ) : Mark H (x^n) (a₁*n) := by
  refine ⟨p.room,pow_nonneg p.nn _,?_⟩
  rw [unitPow,show a₁*(n:ℝ)/1000000=a₁/1000000*n by ring,
    Real.rpow_mul_natCast p.pos.le]
  exact pow_le_pow_left₀ p.nn p.bound _
theorem Mark.rpow (p : Mark H x a₁) (he : 0≤ρ) : Mark H (x^ρ) (a₁*ρ) := by
  refine ⟨p.room,Real.rpow_nonneg p.nn _,?_⟩
  rw [unitPow,show a₁*ρ/1000000=a₁/1000000*ρ by ring,Real.rpow_mul p.pos.le]
  exact Real.rpow_le_rpow p.nn p.bound he
theorem Mark.base (hh : 1 ≤ (H:ℝ)) : Mark H H 1000000 := by
  exact ⟨hh,Nat.cast_nonneg _,by norm_num [unitPow]⟩
theorem Mark.unit (hh : 1 ≤ (H:ℝ)) : Mark H 1 0 := by
  exact ⟨hh,zero_le_one,by norm_num [unitPow]⟩
theorem Mark.sum3 (p : Mark H x a₁) (q : Mark H y a₁) (r : Mark H z a₁)
    (hc : Mark H 3 1) : Mark H (x+(y+z)) (1+a₁) := by
  have hi : Mark H (unitPow H a₁) a₁ := ⟨p.room,p.nn.trans p.bound,le_rfl⟩
  exact (hc.mul hi).smaller (add_nonneg p.nn (add_nonneg q.nn r.nn))
    (by linarith [p.bound,q.bound,r.bound])

end MX83

