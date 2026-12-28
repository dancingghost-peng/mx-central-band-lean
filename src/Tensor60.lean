import RawSquare60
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
abbrev SideAxis := ℕ × ℕ × ℤ
abbrev Joint := ℤ × (SideAxis × SideAxis)

def weave (u : Joint) : Seed × (ℤ × ℤ) :=
  ((u.1,(u.2.1.1,u.2.2.1),(u.2.1.2.1,u.2.2.2.1)),u.2.1.2.2,u.2.2.2.2)
def unweave (u : Seed × (ℤ × ℤ)) : Joint :=
  ((u.1.1),(u.1.2.1.1,u.1.2.2.1,u.2.1),(u.1.2.1.2,u.1.2.2.2,u.2.2))

namespace Scene
variable (s : Scene)
def legs := s.S ×ˢ s.C ×ˢ (MX49.frequencies s.U).erase 0
def joined := (both s.R).erase 0 ×ˢ s.legs ×ˢ s.legs

theorem weave_eq (F : Seed → ℤ × ℤ → ℂ) :
    ∑ p ∈ s.seeds, ∑ x ∈ MX49.plane s.U, F p x =
      ∑ u ∈ s.joined, F (weave u).1 (weave u).2 := by
  rw [show (∑ p ∈ s.seeds, ∑ x ∈ MX49.plane s.U, F p x) =
     ∑ a ∈ s.seeds ×ˢ MX49.plane s.U, F a.1 a.2 by rw [sum_product]]
  refine sum_bij' (fun a _ => unweave a) (fun u _ => weave u) ?_ ?_
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
  · intro a ha
    simp only [seeds,MX49.plane,mem_product,unweave,legs,joined] at ha ⊢
    tauto
  · intro u hu
    simp only [seeds,MX49.plane,mem_product,weave,legs,joined] at hu ⊢
    tauto

def amplitude (r : ℤ) (k : ℕ) (n : ℤ) :=
  ∑ a ∈ s.legs, s.leg r k n a.1 a.2.1 a.2.2

theorem hermitian (k : ℕ) (n : ℤ) :
    ∑ u ∈ s.joined, s.couple (weave u).1 (weave u).2 k n =
    ∑ r ∈ (both s.R).erase 0, s.outer k n * ((‖s.amplitude r k n‖^2:ℝ):ℂ) := by
  rw [joined,sum_product]
  apply sum_congr rfl;intro r _
  rw [←Complex.normSq_eq_norm_sq,←Complex.mul_conj,←Complex.star_def,amplitude,star_sum,
    sum_mul_sum, mul_sum,sum_product]
  apply sum_congr rfl;intro i _
  rw [mul_sum]
  rfl
end Scene
end MX60
