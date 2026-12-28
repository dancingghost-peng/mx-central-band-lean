import Levels69
open Finset Filter
noncomputable section
namespace MX69
open MX MX66G MX66J
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000
open DirichletCharacter
open MX54 (Ch prim LS)

open MX53 (B bp)
variable {C : Finset UVJ} {Z : ℕ}
def Light (C : Finset UVJ) (Z : ℕ) :=
  ∀ a ∈ C, pn a ∈ Icc 1 Z ∧ ((C.filter fun t => pn t = pn a).card:ℝ) ≤ B^2

def coef (C : Finset UVJ) (v n : ℕ) : ℂ :=
  if n.Coprime v then (((C).filter fun a => pn a = n).card:ℂ) else 0

theorem coef_eq (s : Light C Z) (v d : ℕ) (χ : Ch d) :
    value C v χ = ∑ n ∈ Icc 1 Z, coef C v n * χ n := by
  unfold value
  rw [←sum_fiberwise_of_maps_to (g:=pn) (fun a ha => (s a ha).1)]
  apply sum_congr rfl
  intro n _
  rw [coef,ite_mul,zero_mul,←nsmul_eq_mul,← sum_const]
  calc
    _ = ∑ _a ∈ ((C).filter fun a => pn a = n), if n.Coprime v then χ n else (0:ℂ) :=
      sum_congr rfl fun a ha => by rw [(mem_filter.mp ha).2]
    _ = _ := by rw [sum_ite_irrel,sum_const_zero]


theorem coef_le (s : Light C Z) (v n : ℕ) : ‖coef C v n‖ ≤ B^2 := by
  unfold coef
  split
  · rw [Complex.norm_natCast]
    by_cases h : n ∈ C.image pn
    · obtain ⟨a,ha,rfl⟩ := mem_image.mp h
      exact (s a ha).2
    rw [filter_eq_empty_iff.mpr (fun a ha he => h (mem_image.mpr ⟨a,ha,he⟩))]
    simp [sq_nonneg]
  simp [sq_nonneg]

theorem large (ls : LS) (s : Light C Z) (v D : ℕ) :
    (∑ d ∈ Icc 2 D, packet C v d) ≤ ((D:ℝ)^2+Z)*(Z*B^4) := by
  simp only [packet,coef_eq s]
  apply (ls D Z (coef C v)).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (sum_le_sum (s:=Icc 1 Z) fun n _ =>
    pow_le_pow_left₀ (norm_nonneg _) (coef_le s v n) 2).trans
  simp [Nat.card_Icc,←pow_mul]


end MX69
