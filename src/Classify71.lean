import Single71
open Finset Filter
noncomputable section
namespace MX71
open MX MX66 MX66G MX66J
open MX48 (Qs)
open scoped FourierTransform Classical
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 18000
variable {H d X q n k j c L : ℕ} {s : MX66.Scene} {r : ℤ}
open MX19.Estimate.Spec Real
variable {i : Shape} {e : MX48.Ax} {u : Bool} {h : ℤ}
open MX19
open MX48 (tile low)
variable {W l a b m : ℕ} {hw : 0 < W} {κ : Key} {x : Four} {t : ℕ}
open MX48 (rough cut)
open MX53 (Room few rough_prod)
open MX54 (high_room tlarge)
open MX55 (fiber_three size short_bound width_le)
open MX50 (width Divs)
variable {Q : Finset ℕ}
open MX48 (moduli bands band oriented Perm undo preserve invert)
open MX55 (active55 tileSum highTile activeTags)
open MX48 (slope vec)
open MX55 (routeT routeW routeB sorted55 perm55)


def hasSingle (H : ℕ) (e : MX48.Ax) := ∃ σ : Perm, Nonempty (Single H (oriented e σ))

theorem forced_single (he : e ∈ others H) {σ : Perm}
    (hx : x ∈ active55 H (H/2) (oriented e σ))
    (ha : routeT (MX48.slope x x.j + MX48.slope x x.k) (MX48.slope x x.j)) :
    hasSingle H e := by
  rcases direction hx ha with h|h
  · exact ((mem_filter.mp he).2 ⟨σ,h⟩).elim
  exact ⟨σ,h⟩

def leftover (y : Four) :=
  let u := MX48.slope y y.u
  let z := MX48.slope y y.j
  let k := MX48.slope y y.k
  let v := MX48.slope y y.v
  46250/100000 < v ∨ routeB (u+z) ∨ routeB (u+k) ∨ routeB (u+v) ∨ routeW (z+k) z

theorem reduce_sorted (he : e ∈ others H) {σ : Perm} {y : Four}
    (hy : y ∈ active55 H (H/2) (oriented e σ)) (h : MX55.passes y) :
    leftover y ∨ hasSingle H e := by
  unfold MX55.passes MX55.routes at h
  unfold leftover
  dsimp only
  rcases h with h|h|h|h|h|h|h|h
  · exact Or.inl (Or.inl h)
  · exact Or.inl (Or.inr (Or.inl h))
  · exact Or.inl (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · right
    let τ : Perm := (Equiv.swap 0 1).trans (Equiv.swap 2 3)
    have hy' := reindex τ hy
    rw [show oriented (oriented e σ) τ = oriented e (σ.trans τ) by funext i; rfl] at hy'
    refine forced_single he hy' ?_
    simp only [MX48.slope,preserve]
    exact h
  · exact Or.inr (forced_single he hy h)
  · right
    let τ : Perm := Equiv.swap 2 3
    have hy' := reindex τ hy
    rw [show oriented (oriented e σ) τ = oriented e (σ.trans τ) by funext i; rfl] at hy'
    refine forced_single he hy' ?_
    simp only [MX48.slope,preserve]
    exact h
  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr h))))

theorem classify71 (he : e ∈ others H) (hx : x ∈ active55 H (H/2) e) :
    leftover (sorted55 x) ∨ hasSingle H e := by
  obtain ⟨hm,hl,ht⟩ := mem_filter.mp hx
  have hy : sorted55 x ∈ active55 H (H/2) (oriented e (perm55 x).symm) :=
    reindex (perm55 x).symm hx
  exact reduce_sorted he hy (MX55.outside_all (mem_filter.mp he).1 hm hl ht).2

theorem all_tags71 (he : e ∈ others H) :
    (∃ y ∈ active55 H (H/2) e, leftover (sorted55 y)) ∨ hasSingle H e := by
  obtain ⟨x,hx,hl,ht,_⟩ := MX55.witness55 (mem_filter.mp he).1
  have h : x ∈ active55 H (H/2) e := mem_filter.mpr ⟨hx,hl,ht⟩
  exact (classify71 he h).imp_left fun r => ⟨x,h,r⟩

end MX71
