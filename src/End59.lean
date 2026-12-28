import Sieve59
import Samples59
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
variable {H : ℕ} {Q K f z : ℝ}

structure Rows (H : ℕ) where
  I : Finset ℕ
  v : ℕ → Row H
  w : ℕ → ℂ
  weight : ∀ i ∈ I, ‖w i‖ ≤ (H:ℝ)^4
  card : (I.card:ℝ) ≤ (H:ℝ)^50
  center : ∀ i ∈ I, 0 ∈ (v i).J

def Rows.slots (t : Rows H) := t.I.sigma (fun i => (t.v i).J.erase 0)
def Rows.nonzero (t : Rows H) :=
  ∑ i ∈ t.I, t.w i*((t.v i).uncut-(t.v i).dual 0)

structure Layout (g : Grid H Q K f z) (t : Rows H) where
  sieve : Sieve g
  index : Index → ℕ
  toSlot : Set.BijOn (fun s : Index =>
    (⟨index s, direction (g.d s.1).neg s.2.2.1⟩ : Slot)) ↑(g.cells \ sieve.omitSet) ↑t.slots
  localData : ∀ s ∈ g.cells \ sieve.omitSet,
    let d := g.d s.1
    let c := s.2.2.2
    let v := t.v (index s)
    v.k = c/d.r.P ∧ v.P = d.r.P ∧ v.B = d.r.B ∧ v.Y = d.Y ∧
    v.σ = d.σ ∧ v.u = d.u ∧ v.p = d.p s.2.1 ∧ v.y = c/d.r.scale ∧
    -v.A*v.D = direction d.neg (d.r.sg*((d.r.A*label d.r.a d.r.b d.r.j d.r.U s.2.1:ℕ):ℤ)) ∧
    t.w (index s) = g.w s.1*(phi d.r.K d.r.P).f (log c)

theorem layout_eq (g : Grid H Q K f z) (t : Rows H) (e : Layout g t) :
    g.signed = ∑ i ∈ t.I, t.w i*∑ l ∈ (t.v i).J.erase 0, (t.v i).dual l := by
  rw [←remove_extra g e.sieve]
  let f := fun s : Index => (⟨e.index s, direction (g.d s.1).neg s.2.2.1⟩ : Slot)
  apply Eq.trans (b:=∑ s ∈ t.slots, t.w s.1*(t.v s.1).dual s.2)
  · apply sum_bij (fun s _ => f s)
    · exact fun _ hs => e.toSlot.1 hs
    · intro i hi j hj h
      exact e.toSlot.2.1 hi hj h
    · intro y hy
      obtain ⟨x,hx,h⟩ := e.toSlot.2.2 hy
      exact ⟨x,hx,h⟩
    intro s hs
    obtain ⟨hk,hp,hb,hY,hσ,hu,ha,hy,hn,hw⟩ := e.localData s hs
    have hc := (mem_filter.mp (mem_product.mp (mem_product.mp (mem_sigma.mp (Finset.mem_sdiff.mp hs).1).2).2).2).2.2.1
    have hd := (g.d s.1).r.size.base.trans hc
    dsimp only [Grid.atCell,f,Row.dual]
    rw [hk,hp,hb,hY,hσ,hu,ha,hy,hn,hw,Nat.div_mul_cancel hd,Box.num]
    cases (g.d s.1).neg <;> simp [direction]
  · rw [Rows.slots,Finset.sum_sigma]
    simp only [mul_sum]

theorem end59 :
    ∃ C D : ℝ, 0 ≤ C ∧ 0 ≤ D ∧ ∀ᶠ H : ℕ in atTop, ∀ {Q K f z : ℝ}
      (g : Grid H Q K f z) (t : Rows H), Layout g t →
      ‖t.nonzero‖ ≤ C*(H:ℝ)^(-save)*reference Q K ((H:ℝ)^z) + D/(H:ℝ)^32 := by
  obtain ⟨C,hc,h⟩ := signed59
  obtain ⟨D,hd,h'⟩ := table_tail
  refine ⟨C,D,hc,hd,?_⟩
  filter_upwards [h,eventually_ge_atTop (1:ℕ)] with H hh hH
  intro Q K f z g t l
  have he : t.nonzero = g.signed + ∑ i ∈ t.I, t.w i*(t.v i).error := by
    rw [Rows.nonzero,layout_eq g t l,←sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    rw [Row.error,←sum_erase_add _ _ (t.center i hi)]
    ring
  rw [he]
  exact (norm_add_le ..).trans (add_le_add (hh g)
    (h' (by exact_mod_cast hH : 1 ≤ (H:ℝ)) t.I t.v t.w t.card t.weight))

end MX59
