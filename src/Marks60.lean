import Before60
import Mobius23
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
abbrev Arm := ℕ × ℕ
abbrev Seed := ℤ × ((ℕ × ℕ) × (ℕ × ℕ))
def marked (p : Seed) (a : Arm × Arm) : Tuple :=
  ⟨p.1,p.2.1.1,p.2.1.2,p.2.2.1,p.2.2.2,a.1.1,a.2.1,a.1.2,a.2.2⟩
def seed (b : Tuple) : Seed := (b.r, (b.j,b.l), (b.c,b.e))
def arms (b : Tuple) : Arm × Arm := ((b.d,b.u),(b.f,b.v))
def bare (p : Seed) := marked p ((1,1),(1,1))

namespace Scene
variable (s : Scene)
def seeds := ((both s.R).erase 0) ×ˢ ((s.S ×ˢ s.S) ×ˢ (s.C ×ˢ s.C))
def divs (c : ℕ) := c.divisors ×ˢ s.X.divisors
def marks (p : Seed) := s.divs p.2.2.1 ×ˢ s.divs p.2.2.2

theorem side_mem (c d u : ℕ) : (c,d,u) ∈ s.side ↔ c ∈ s.C ∧ (d,u) ∈ s.divs c := by
  simp [side,divs]

theorem pool_mem (b : Tuple) : b ∈ s.pool ↔ seed b ∈ s.seeds ∧ arms b ∈ s.marks (seed b) := by
  constructor
  · intro h
    obtain ⟨⟨r,⟨j,l⟩,⟨c,d,u⟩,⟨e,f,v⟩⟩,hp,rfl⟩ := mem_image.mp h
    simp only [seeds,seed,arms,marks,mem_product,side_mem] at hp ⊢
    tauto
  · rintro ⟨hp,ha⟩
    refine mem_image.mpr ⟨(b.r,(b.j,b.l),(b.c,b.d,b.u),(b.e,b.f,b.v)),?_,rfl⟩
    simp only [seeds,seed,arms,marks,mem_product,side_mem] at hp ha ⊢
    tauto

theorem split_pool (F : Tuple → ℂ) :
    ∑ b ∈ s.pool, F b = ∑ p ∈ s.seeds, ∑ a ∈ s.marks p, F (marked p a) := by
  rw [sum_sigma']
  exact sum_bij' (fun b _ => ⟨seed b,arms b⟩) (fun w _ => marked w.1 w.2)
    (fun b h => mem_sigma.mpr ((s.pool_mem b).mp h))
    (fun w h => (s.pool_mem _).mpr (mem_sigma.mp h))
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
end Scene
end MX60
