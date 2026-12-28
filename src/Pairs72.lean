import Gap72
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
open MX48 (Qs moduli_gt N M dims)
open MX53 (Room)
open Real
variable {i : ℕ} {B : ℝ}


def ok (y : Four) :=
  MXB72.BBox (MX48.slope y y.u) (MX48.slope y y.j)
      (MX48.slope y y.k) (MX48.slope y y.v)

def pair (H : ℕ) (e : MX48.Ax) :=
  ∃ σ : Perm, ∃ y ∈ active55 H (H/2) (oriented e σ), ok y

theorem rotate_pair {σ : Perm} {y : Four} (hy : y ∈ active55 H (H/2) (oriented e σ))
    (τ : Perm) (ho : ok (undo τ.symm y)) : pair H e := by
  have h := MX71.reindex τ hy
  rw [show oriented (oriented e σ) τ = oriented e (σ.trans τ) by funext i; rfl] at h
  exact ⟨σ.trans τ,_,h,ho⟩

theorem choose_pair {σ : Perm} {y : Four} (hy : y ∈ active55 H (H/2) (oriented e σ))
    (h₁ : MX48.slope y y.u ≤ MX48.slope y y.j)
    (h₂ : MX48.slope y y.j ≤ MX48.slope y y.k)
    (h₃ : MX48.slope y y.k ≤ MX48.slope y y.v)
    (ha : near y) : pair H e := by
  obtain ⟨hm,_,ht⟩ := mem_filter.mp hy
  obtain ⟨hs,hr⟩ := MX55.slopes (by omega : y.prod ≤ H) hm
  let r := MX48.slope y y.u
  let z := MX48.slope y y.j
  let k := MX48.slope y y.k
  let v := MX48.slope y y.v
  change r ≤ z at h₁
  change z ≤ k at h₂
  change k ≤ v at h₃
  change r+z+k+v=1 at hs
  change 13/100 ≤ r at hr
  change routeB (r+z) ∨ routeB (r+k) ∨ routeB (r+v) at ha
  rcases ha with ⟨_,h⟩|⟨_,h⟩|⟨h,h'⟩
  · let τ : Perm := (Equiv.swap 1 2).trans (Equiv.swap 2 3)
    apply rotate_pair hy τ
    simp only [ok,MX48.slope,preserve]
    change MXB72.BBox r k v z
    constructor <;> linarith
  · let τ : Perm := Equiv.swap 2 3
    apply rotate_pair hy τ
    simp only [ok,MX48.slope,preserve]
    change MXB72.BBox r z v k
    constructor <;> linarith
  · by_cases h4 : 1/2 ≤ r+v
    · let τ : Perm := (Equiv.swap 0 1).trans (Equiv.swap 2 3)
      apply rotate_pair hy τ
      simp only [ok,MX48.slope,preserve]
      change MXB72.BBox z r v k
      constructor <;> linarith
    · refine ⟨σ,y,hy,?_⟩
      change MXB72.BBox r z k v
      constructor <;> linarith

theorem select (he : e ∈ left H) (hx : x ∈ active55 H (H/2) e) :
    long (sorted55 x) ∨ pair H e := by
  rcases classify he hx with h|h
  · exact Or.inl h
  right
  obtain ⟨h1,h2,h3⟩ := MX55.ordered x
  have hy : sorted55 x ∈ active55 H (H/2) (oriented e (perm55 x).symm) :=
    MX71.reindex (perm55 x).symm hx
  exact choose_pair hy h1 h2 h3 h

end MX72
