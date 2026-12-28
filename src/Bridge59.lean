import Signed59
open Finset Filter
noncomputable section
namespace MX59
open MX MX18 MX19 MX19.Estimate MX19.Estimate.Spec MX58
open scoped FourierTransform ContDiff Classical SchwartzMap
open Real MeasureTheory FourierTransform
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 18000

variable {H : ℕ} {Q K f z : ℝ}
open MX49
abbrev Index := Σ _ : ℕ, Pair × ℕ × ℕ
abbrev Slot := Σ _ : ℕ, ℤ

def Block.cells (d : Block H eps) :=
  d.r.E ×ˢ (d.r.S ×ˢ d.r.C.filter (fun c => 0 < c ∧ d.r.W ∣ c ∧ c.Coprime d.r.B))

def Grid.cells (g : Grid H Q K f z) := g.I.sigma fun i => (g.d i).cells
def Grid.atCell (g : Grid H Q K f z) (s : Index) : ℂ :=
  let d := g.d s.1
  let c := s.2.2.2
  g.w s.1 * (phi d.r.K d.r.P).f (log c) *
    freq ((d.p s.2.1).test (c/d.r.scale)) d.Y d.σ (c/d.r.P) d.r.P d.u
      (direction d.neg (d.r.num s.2.1 c)) (direction d.neg s.2.2.1)

theorem on_cells (g : Grid H Q K f z) :
    (∑ s ∈ g.cells, g.atCell s) = g.signed := by
  unfold Grid.cells Grid.signed
  rw [Finset.sum_sigma]
  apply sum_congr rfl
  intro i _
  unfold Block.cells Block.value Box.modes
  rw [sum_product]
  simp only [sum_product,sum_filter]
  have hp (c : ℕ) : star ((phi (g.d i).r.K (g.d i).r.P).f (log c)) =
      (phi (g.d i).r.K (g.d i).r.P).f (log c) := by
    change star ((one.bump _ : ℝ):ℂ) = ((one.bump _:ℝ):ℂ)
    simp
  unfold Grid.atCell
  cases h : (g.d i).neg <;>
    simp only [h,MX49.orient,Bool.false_eq_true,ite_false,ite_true,star_sum,apply_ite (star : ℂ → ℂ),
      star_zero,star_mul,star_star,hp,mul_sum,mul_ite,mul_zero,mul_assoc]
  all_goals
    apply sum_congr rfl
    intro x _
    apply sum_congr rfl
    intro l _
    apply sum_congr rfl
    intro c _
    split <;> ring

end MX59
