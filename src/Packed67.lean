import Live67
open Finset Filter
noncomputable section
namespace MX67S
open MX MX18 MX19 MX19.Estimate MX19.Estimate.Spec MX48 MX49 MX52A MX59 MX66 MX58
open MX66J MX66G MX66P
open scoped FourierTransform Classical
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 16000
variable {s : Seeds32}

def All (R : References42) (r : Ready42 s) (H : ℕ) (g : Scene) : Prop :=
  ∀ i : g.I, ∀ w ⊆ (g.selected i).mask, ∀ (b : Bool) (j : Dy ((g.selected i).cut H)),
    rows R r g i w b H j → Price H (g.selected i) w b j

theorem on_aux (R : References42) (r : Ready42 s) :
    ∀ᶠ H : ℕ in atTop, ∀ {i : Shape} {d X U : ℕ} {C : Finset ℕ} (f : Frame H i d)
      (ax : Short i X) (hx : H ≤ X) (_ : X < 2*H) (a : Aux H i d U X C)
      (_ : FloorOK H i) (_ : U ≤ i.j) (_ : ∀ c ∈ C, (c:ℝ) ≤ speed H),
      All R r H (scene f ax hx U C a.prime) := by
  filter_upwards [live67 R r,MX66.slow] with H h h'
  intro i d X U C f ax hx hu a hg hU hc
  have co := (data63 f h' ax hx hu a hU hc).1
  exact h _ co (checks67 f h'.large ax hx hu a hg co)

theorem packed67 (R : References42) (r : Ready42 s) :
    ∀ᶠ H : ℕ in atTop,
      ∀ {i : Shape} {d X L : ℕ} {B : ℝ} {Q : Finset ℕ} (w : Packed H i)
        (sm : MX49.Small H B) (hm : ∀ q ∈ Q, Thin H B q)
        (hq : ∀ q ∈ Q, 1 < q) (hd : d ∈ bands Q) (a b : ℕ)
        (hx : H ≤ X) (_ : X < 2*H) (_ : 0 < L)
        (hl : 2*(L:ℝ) ≤ speed H),
      let f := w.frame sm hm hq hd
      let ax := actual f X a b
      let g := scene f ax hx (rad63 H i d L) (bandPrimes X L) (prime63 f hl X)
      All R r H g ∧ ∀ c, ∀ hc : c ∈ g.C, All R r H (g.single hc) := by
  filter_upwards [on_aux R r,MX66.slow] with H h h'
  intro i d X L B Q w sm hm hq hd a b hx hu hp hl f ax g
  have a' := aux63 f h' hl X
  refine ⟨h f ax hx hu a' w.physical.1 (rad63_le f hp) (band_size hl),?_⟩
  intro c hc
  exact h f ax hx hu (singleton63 a' hc) w.physical.1 (rad63_le f hp)
    (by intro t ht;rw [mem_singleton.mp ht];exact band_size hl c hc)
end MX67S
