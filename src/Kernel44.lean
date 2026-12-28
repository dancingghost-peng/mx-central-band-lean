import Units44
open MeasureTheory Filter Set Real
open scoped Topology UpperHalfPlane ENNReal ContDiff
noncomputable section
namespace MX19
namespace Estimate
namespace Spec
set_option autoImplicit false
set_option maxHeartbeats 900000

open scoped MatrixGroups Modular Pointwise ComplexInnerProductSpace
open CongruenceSubgroup ModularGroup Finset
open scoped Classical
variable {n m i j p q k : ℕ} {h : Bool} {F G H : Field31} {f g : ℍ → ℂ}

open Module Module.End
/-- Pointwise BB Proposition 1, after the substitution |x|=(Nb)^2.
The kernel includes N but no coefficient, with the q-divisible terms set to zero. -/
def Bounds44 (K : ℕ → ℂ) (q C δ : ℝ) :=
  ∀ b : ℕ, 0 < b →
    ‖K b‖ ≤ C * q^((7:ℝ)+δ) / b ∧
    (q^16 ≤ (b:ℝ) → ‖K b‖ ≤ C / (b:ℝ)^2)

variable {C δ ε Q : ℝ} {K : ℕ → ℂ}
theorem kernel44 (hc : 0 < C) (hq : 1 ≤ Q) (hd : 0 < δ) (d1 : δ ≤ 1)
    (de : 17 * δ ≤ ε) (z : Bounds44 K Q C δ) {b : ℕ} (hb : 0 < b) :
    ‖K b‖ ≤ C * Q^((7:ℝ)+ε) / (b:ℝ)^((1:ℝ)+δ) := by
  have bp : 0 < (b:ℝ) := by exact_mod_cast hb
  have qp : 0 < Q := by linarith
  obtain ⟨a,e⟩ := z b hb
  by_cases t : Q^16 ≤ (b:ℝ)
  · refine (e t).trans (div_le_div₀ (by positivity) ?_ (by positivity) ?_)
    · exact le_mul_of_one_le_right hc.le (Real.one_le_rpow hq (by linarith : (0:ℝ) ≤ 7+ε))
    · have h : 1 ≤ (b:ℝ) := by exact_mod_cast hb
      simpa only [Real.rpow_two] using
        Real.rpow_le_rpow_of_exponent_le h (show 1+δ ≤ 2 by linarith)
  have l : (b:ℝ)^δ ≤ Q^((16:ℝ)*δ) := by
    simpa using (Real.rpow_le_rpow bp.le (lt_of_not_ge t).le hd.le).trans_eq
      (Real.rpow_natCast_mul qp.le 16 δ).symm
  refine a.trans ?_
  rw [Real.rpow_add bp,Real.rpow_one,div_le_div_iff₀ bp (by positivity)]
  calc
    _ = C * (Q^((7:ℝ)+δ) * (b:ℝ)^δ) * b := by ring
    _ ≤ C * (Q^((7:ℝ)+δ) * Q^((16:ℝ)*δ)) * b := by gcongr
    _ ≤ _ := by
      rw [← Real.rpow_add qp]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hq (by linarith))
          hc.le) bp.le

def absolute44 (a : ℕ → ℂ) :=
  ∀ σ : ℝ, 1 < σ → Summable fun b : ℕ => ‖a b‖ / (b:ℝ)^σ
def mass44 (a : ℕ → ℂ) (δ : ℝ) := ∑' b : ℕ, ‖a b‖ / (b:ℝ)^((1:ℝ)+δ)

theorem dual44 (a : ℕ → ℂ) (hz : a 0 = 0) (abs : absolute44 a)
    (hc : 0 < C) (hq : 1 ≤ Q) (hd : 0 < δ) (d1 : δ ≤ 1)
    (de : 17 * δ ≤ ε) (z : Bounds44 K Q C δ) :
    Summable (fun b => star (a b) * K b) ∧
    ‖∑' b, star (a b) * K b‖ ≤ C * Q^((7:ℝ)+ε) * mass44 a δ := by
  have qp : 0 < Q := by linarith
  have s := (abs (1+δ) (by linarith)).mul_left (C * Q^((7:ℝ)+ε))
  have u (b : ℕ) : ‖star (a b) * K b‖ ≤
      C * Q^((7:ℝ)+ε) * (‖a b‖ / (b:ℝ)^((1:ℝ)+δ)) := by
    by_cases r : b = 0
    · simp [r,hz]
    rw [norm_mul,norm_star]
    refine (mul_le_mul_of_nonneg_left
      (kernel44 hc hq hd d1 de z (Nat.pos_of_ne_zero r)) (norm_nonneg (a b))).trans ?_
    exact le_of_eq (by ring)
  have v := Summable.of_norm_bounded s u
  refine ⟨v,(norm_tsum_le_tsum_norm v.norm).trans ?_⟩
  rw [mass44,← tsum_mul_left]
  exact v.norm.tsum_le_tsum u s

end Spec
end Estimate
end MX19
