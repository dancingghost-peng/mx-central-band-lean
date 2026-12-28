import Arm60
import Feasible60
import Core60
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
variable (s : Scene) (p : Seed)
def test (p : Seed) (k : ℕ) (n : ℤ) :=
  accept p.1 p.2.2.1 s.X (n-(k:ℤ)*p.2.1.1) ∧ accept p.1 p.2.2.2 s.X (n-(k:ℤ)*p.2.1.2)
def direct (p : Seed) := ∑ x ∈ s.support (bare p), ∑ k ∈ s.baseK p,
    (s.K.val k:ℂ)*∑ n ∈ s.places, if s.test p k n then s.body (bare p) x k n else 0

def square := ∑ p ∈ s.seeds, if ordered (bare p) then s.direct p else 0

def atom (a : Arm × Arm) (k : ℕ) (n : ℤ) :=
  tooth p.1 p.2.2.1 (n-(k:ℤ)*p.2.1.1) a.1 * tooth p.1 p.2.2.2 (n-(k:ℤ)*p.2.1.2) a.2

theorem atom_sum (hp : p ∈ s.seeds) (k : ℕ) (n : ℤ) :
    ∑ a ∈ s.marks p, atom p a k n = if s.test p k n then 1 else 0 := by
  obtain ⟨hr,h⟩ := mem_product.mp hp
  obtain ⟨hc,he⟩ := mem_product.mp (mem_product.mp h).2
  obtain ⟨h₁,h₂,_⟩ := s.aux _ hc
  obtain ⟨h₃,h₄,_⟩ := s.aux _ he
  have hz := (mem_erase.mp hr).1
  rw [marks,sum_product]
  simp only [atom,←mul_sum]
  rw [←sum_mul,divs,divs,teeth hz h₁.pos s.xp h₂,teeth hz h₃.pos s.xp h₄,test]
  split_ifs <;> first | ring1 | exfalso;tauto

theorem tile_atom (a : Arm × Arm) (ha : a ∈ s.marks p) :
    s.tile (marked p a) = ∑ x ∈ s.support (bare p), ∑ k ∈ s.baseK p, (s.K.val k:ℂ)*
      ∑ n ∈ s.places, atom p a k n * s.body (bare p) x k n := by
  refine sum_congr rfl ?_
  intro x _
  rw [cross,s.sameK ha]
  apply sum_congr rfl
  intro k _
  rw [prog,sum_filter,mul_comm (marked p a).coeff,mul_assoc]
  congr 1
  rw [mul_sum]
  apply sum_congr rfl
  intro n _
  change (marked p a).coeff * (if p.1*((p.2.2.1*a.1.1*a.1.2:ℕ):ℤ) ∣ n-(k:ℤ)*p.2.1.1 ∧
    p.1*((p.2.2.2*a.2.1*a.2.2:ℕ):ℤ) ∣ n-(k:ℤ)*p.2.1.2 then s.body (bare p) x k n else 0) = _
  unfold atom tooth Tuple.coeff marked
  simp only
  split_ifs <;> first | ring1 | solve_by_elim | exfalso;tauto

theorem direct_eq (hp : p ∈ s.seeds) :
    ∑ a ∈ s.marks p, s.tile (marked p a) = s.direct p := by
  rw [sum_congr rfl (s.tile_atom p),sum_comm,direct]
  apply sum_congr rfl;intro x _
  rw [sum_comm]
  apply sum_congr rfl;intro k _
  rw [←mul_sum,sum_comm]
  congr 1
  apply sum_congr rfl;intro n _
  rw [←sum_mul,s.atom_sum p hp]
  split <;> simp

theorem square_eq : s.expanded = s.square := by
  rw [s.no_loss,s.split_pool,square]
  apply sum_congr rfl
  intro p hp
  by_cases h : ordered (bare p)
  · rw [if_pos h,←s.direct_eq p hp]
    exact sum_congr rfl (fun a _ => if_pos (show ordered (marked p a) from h))
  · rw [if_neg h]
    exact sum_eq_zero (fun a _ => if_neg (show ¬ordered (marked p a) from h))
end Scene
end MX60
