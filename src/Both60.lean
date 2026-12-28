import Restrict60
import Swap60
open Finset Filter
noncomputable section
namespace MX60
open MX59 MX49
open MX MX18 MX19 MX19.Estimate MX19.Estimate.Spec MX58
open scoped FourierTransform ContDiff Classical SchwartzMap
open Real MeasureTheory FourierTransform
set_option autoImplicit false
set_option maxHeartbeats 5400000
set_option maxRecDepth 18000
namespace Scene
variable (s : Scene)

def complete := ∑ p ∈ s.seeds, if p.1.natAbs.Coprime (bare p).P then s.direct p else 0

theorem upper_eq : star s.square = ∑ p ∈ s.seeds,
    if p.2.2.2 ≤ p.2.2.1 ∧ p.1.natAbs.Coprime (bare p).P then s.direct p else 0 := by
  rw [square,star_sum]
  symm
  refine sum_bij' (fun p _ => turnSeed p) (fun p _ => turnSeed p)
    (fun p h => s.turn_mem p h) (fun p h => s.turn_mem p h)
    (fun _ _ => rfl) (fun _ _ => rfl) ?_
  intro p _
  rw [s.turn_direct]
  have he : ordered (bare (turnSeed p)) ↔
      p.2.2.2 ≤ p.2.2.1 ∧ p.1.natAbs.Coprime (bare p).P := by
    rw [ordered,turnP];rfl
  split_ifs <;> first | simp;done | exfalso;tauto

theorem complete_eq : s.complete = s.square + star s.square - s.diag := by
  rw [s.upper_eq,square,diag,←sum_add_distrib,←sum_sub_distrib]
  refine sum_congr rfl ?_
  intro p _
  have he : ordered (bare p) ↔
      p.2.2.1 ≤ p.2.2.2 ∧ p.1.natAbs.Coprime (bare p).P := Iff.rfl
  have he' : same p ↔ p.2.2.1=p.2.2.2 := Iff.rfl
  split_ifs <;> first | ring1 | exfalso;grind

theorem combine {B : ℝ} (h : ‖s.square‖ ≤ B)
    (hu : ∀ c, ∀ hc : c ∈ s.C, ‖(s.single hc).square‖ ≤ B) :
    ‖s.complete‖ ≤ (2+s.C.card:ℝ)*B := by
  rw [s.complete_eq,s.diag_eq]
  have hd : ‖∑ c ∈ s.C, s.part c‖ ≤ s.C.card*B := by
    apply (norm_sum_le ..).trans
    apply le_trans (b:=∑ _ ∈ s.C, B)
    · exact sum_le_sum (fun c hc => by rw [s.one_part hc];exact hu c hc)
    · simp
  apply (norm_sub_le ..).trans
  have e := norm_add_le s.square (star s.square)
  rw [norm_star] at e
  linarith
end Scene
end MX60
