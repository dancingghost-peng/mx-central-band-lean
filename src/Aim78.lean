import Span78
open Finset Filter
noncomputable section
namespace MX78
open MX MX19 MX19.Estimate MX19.Estimate.Spec
open MX48 (tile low high Ax oriented Perm moduli bands band)
open MX55 (active55 size)
open MX72 (keep Central)
open Real
open scoped FourierTransform Classical ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 20000
variable {H d X M N k j D p r t n m l u q v Y R Z w y z W : ℕ}
variable {e : Ax} {x : Four} {B : ℝ} {P Q : Finset ℕ}
open MX77 (m0 n0 J bigAt colsAt freeCost y0 d0 breadth admissible)
open MX48 (cut rough)
variable {A : Finset Four} {a b : Four}
open MX48 (oriented Perm undo preserve)
theorem rotate (H X t q : ℕ) (e : Ax) (σ : Perm) :
    MX72.unitSum H X t q e = MX72.unitSum H X t q (oriented e σ) := by
  unfold MX72.unitSum
  congr 1
  apply sum_bij' (fun x _ => undo σ.symm x) (fun x _ => undo σ x)
  · intro x h
    exact mem_filter.mpr ⟨MX71.reindex σ (mem_filter.mp h).1,
      by rw [preserve]; exact (mem_filter.mp h).2⟩
  · intro x h
    have ht := MX71.reindex σ.symm (mem_filter.mp h).1
    have ho : oriented (oriented e σ) σ.symm = e := by funext i;simp [oriented]
    exact mem_filter.mpr ⟨by rwa [ho] at ht,by rw [preserve];exact (mem_filter.mp h).2⟩
  · exact fun x _ => MX48.invert σ x
  · exact fun x _ => MX48.invert σ.symm x
  · intro x _;rw [preserve]


def big (H t : ℕ) (e : Ax) :=
  ∃ σ : Perm, ∃ x ∈ active55 H t (oriented e σ), MX72.Far H (breadth H) x.v
def turn (H t : ℕ) (e : Ax) : Perm :=
  if h : big H t e then Classical.choose h else Equiv.refl _
def face (H t : ℕ) (e : Ax) := oriented e (turn H t e)
def outside (H : ℕ) := MX77.outside H (breadth H)
def flying (H t : ℕ) := (outside H).filter (big H t)
def stayed (H t : ℕ) := (outside H).filter (fun e => ¬big H t e)

theorem witness (he : e ∈ flying H t) :
    ∃ x ∈ active55 H t (face H t e), MX72.Far H (breadth H) x.v := by
  have h := (mem_filter.mp he).2
  rw [face,turn,dif_pos h]
  exact Classical.choose_spec h

theorem other (h : MX53.Room H) (he : e ∈ stayed H t) (ht : t ≤ H/2)
    (hx : x ∈ active55 H t e) :
    let y := MX55.sorted55 x
    MX72.long y ∧ MX72.Far H (breadth H) (y.k*y.j*y.u) := by
  obtain ⟨he,hb⟩ := mem_filter.mp he
  obtain ⟨hm,hl,hu⟩ := mem_filter.mp hx
  have hh := MX77.separated h he (mem_filter.mpr ⟨hm,hl,hu.trans ht⟩)
  exact ⟨hh.1,hh.2.resolve_left (fun hv =>
    hb ⟨(MX55.perm55 x).symm,_,MX71.reindex (MX55.perm55 x).symm hx,hv⟩)⟩

theorem fly_sub (H t : ℕ) : flying H t ⊆ MX55.activeTags H := by
  intro e he
  exact (mem_filter.mp (mem_filter.mp (mem_filter.mp (mem_filter.mp he).1).1).1).1
end MX78
