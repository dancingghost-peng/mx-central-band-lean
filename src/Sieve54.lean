import Lift54
open Finset Filter
noncomputable section
namespace MX54
open MX MX18 MX19 MX19.Estimate MX48 MX49 MX50 MX53
open scoped FourierTransform ContDiff Classical
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 12000
open Real

/-- Classical multiplicative large sieve, restricted to conductors at least two. -/
def LS : Prop := ∀ (D Z : ℕ) (a : ℕ → ℂ),
    (∑ d ∈ Icc 2 D, (d:ℝ)/d.totient *
      ∑ χ ∈ prim d, ‖∑ n ∈ Icc 1 Z, a n * χ n‖^2) ≤
      ((D:ℝ)^2+Z) * ∑ n ∈ Icc 1 Z, ‖a n‖^2

variable {C : Finset Four} {Z : ℕ}
def Light (C : Finset Four) (Z : ℕ) :=
  ∀ a ∈ C.image inn, times a ∈ Icc 1 Z ∧ tau (times a) ≤ B

def coef (C : Finset Four) (v n : ℕ) : ℂ :=
  if n.Coprime v then (((C.image inn).filter fun a => times a = n).card:ℂ) else 0

theorem coef_eq (s : Light C Z) (v d : ℕ) (χ : Ch d) :
    value C v χ = ∑ n ∈ Icc 1 Z, coef C v n * χ n := by
  unfold value
  rw [←sum_fiberwise_of_maps_to (g:=times) (fun a ha => (s a ha).1)]
  apply sum_congr rfl
  intro n _
  rw [coef,ite_mul,zero_mul,←nsmul_eq_mul,← sum_const]
  calc
    _ = ∑ _a ∈ ((C.image inn).filter fun a => times a = n), if n.Coprime v then χ n else (0:ℂ) :=
      sum_congr rfl fun a ha => by rw [(mem_filter.mp ha).2]
    _ = _ := by rw [sum_ite_irrel,sum_const_zero]

theorem coef_le (s : Light C Z) (v n : ℕ) : ‖coef C v n‖ ≤ B := by
  unfold coef
  split
  · rw [Complex.norm_natCast]
    by_cases h : n ∈ (C.image inn).image times
    · apply (MX53.fiber _ n h (fun a ha => (s a ha).1 |> mem_Icc.mp |>.1)).trans
      obtain ⟨a,ha,rfl⟩ := mem_image.mp h
      exact (s a ha).2
    rw [filter_eq_empty_iff.mpr (fun a ha he => h (mem_image.mpr ⟨a,ha,he⟩))]
    simp [MX53.B]
  simp [MX53.B]

theorem large (ls : LS) (s : Light C Z) (v D : ℕ) :
    (∑ d ∈ Icc 2 D, packet C v d) ≤ ((D:ℝ)^2+Z)*(Z*B^2) := by
  simp only [packet,coef_eq s]
  apply (ls D Z (coef C v)).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (sum_le_sum (s:=Icc 1 Z) fun n _ =>
    pow_le_pow_left₀ (norm_nonneg _) (coef_le s v n) 2).trans
  simp [Nat.card_Icc]

end MX54
