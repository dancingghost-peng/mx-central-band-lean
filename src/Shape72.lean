import Both71
import Balance56
open Finset Filter
noncomputable section
namespace MX72
open MX MX19 MX19.Estimate MX19.Estimate.Spec
open MX48 (moduli bands band oriented Perm undo preserve invert tile low cut rough)
open MX55 (active55 tileSum highTile activeTags size routeB routeT routeW sorted55 perm55)
open MX71 (fits hasSingle)
open scoped FourierTransform Classical
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
variable {H d X q n k j c t : ℕ} {e : MX48.Ax} {x : Four}

def covered (H : ℕ) (e : MX48.Ax) := MX71.Both.settled H e ∨ MX56.chosenW H e
def done (H : ℕ) := (activeTags H).filter (covered H)
def left (H : ℕ) := (activeTags H).filter fun e => ¬covered H e

theorem strict_W {r z k v : ℝ} (hw : MX56.WBox r z k v)
    (h : ¬routeT (z+k) z) : 3*(z+k)-z < 14154/10000 := by
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩ := hw
  by_cases hz : z < 24000/100000
  · have hh : 128000/100000 ≤ z+k+3*z :=
      le_of_not_gt fun hh => h ⟨h6,by linarith,hz,hh⟩
    linarith
  linarith

theorem leftover_W (he : e ∈ MX71.Both.others H) (σ : Perm)
    (hx : x ∈ active55 H (H/2) (oriented e σ))
    (hw : MX56.WBox (MX48.slope x x.u) (MX48.slope x x.j) (MX48.slope x x.k) (MX48.slope x x.v)) :
    3*(MX48.slope x x.j + MX48.slope x x.k)-MX48.slope x x.j < 14154/10000 := by
  obtain ⟨ha,hn⟩ := mem_filter.mp he
  apply strict_W hw
  intro ht
  have he' : e ∈ MX71.others H := mem_filter.mpr ⟨ha,fun h => hn (Or.inl h)⟩
  exact hn (Or.inr (MX71.forced_single he' hx ht))

def near (y : Four) :=
  let r := MX48.slope y y.u
  routeB (r+MX48.slope y y.j) ∨ routeB (r+MX48.slope y y.k) ∨ routeB (r+MX48.slope y y.v)

def long (y : Four) := 46250/100000 < MX48.slope y y.v

theorem classify (he : e ∈ left H) (hx : x ∈ active55 H (H/2) e) :
    long (sorted55 x) ∨ near (sorted55 x) := by
  obtain ⟨ha,hn⟩ := mem_filter.mp he
  have ht : e ∈ MX71.Both.others H := mem_filter.mpr ⟨ha,fun h => hn (Or.inl h)⟩
  have hw : e ∈ MX56.remaining H := mem_filter.mpr ⟨ha,fun h => hn (Or.inr h)⟩
  have h := MX71.Both.residual_shape ht hx
  obtain ⟨hm,hl,hu⟩ := mem_filter.mp hx
  have no := (MX56.remaining_routes hw hm hl hu).2
  unfold MX71.leftover at h
  unfold long near
  dsimp only at h ⊢
  rcases h with h|h|h|h|h
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr h))
  exact (no h).elim

theorem active_exists (he : e ∈ left H) :
    ∃ x ∈ active55 H (H/2) e, long (sorted55 x) ∨ near (sorted55 x) := by
  obtain ⟨x,hx,hl,ht,_⟩ := MX55.witness55 (mem_filter.mp he).1
  have h : x ∈ active55 H (H/2) e := mem_filter.mpr ⟨hx,hl,ht⟩
  exact ⟨x,h,classify he h⟩
end MX72
