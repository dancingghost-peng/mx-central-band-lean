import Active68
open Finset Filter MeasureTheory Real
noncomputable section
namespace MX68
open MX MX18 MX19 MX19.Estimate MX19.Estimate.Spec MX49 MX58 MX67
open scoped FourierTransform Classical
set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 16000
variable {N j x y : ℕ} {L η ξ Z : ℝ} {sg : ℤ} {s : Seeds32}

open MX48 MX52A MX59 MX66 MX66J MX66G MX66P

theorem onAux (R : References42) (r : Ready42 s) :
    ∀ᶠ H : ℕ in atTop, ∀ {i : Shape} {d X U : ℕ} {C : Finset ℕ} (f : Frame H i d)
      (ax : Short i X) (hx : H ≤ X) (_ : X < 2*H) (a : Aux H i d U X C)
      (_ : FloorOK H i) (_ : U ≤ i.j) (_ : ∀ c ∈ C, (c:ℝ) ≤ speed H),
      Paid H (scene f ax hx U C a.prime) := by
  filter_upwards [MX67S.on_aux R r,actual R r,MX66.slow] with H h act hs
  intro i d X U C f ax hx hu a hg hU hc
  exact act _ (data63 f hs ax hx hu a hU hc).1 (h f ax hx hu a hg hU hc)

theorem packed68 (R : References42) (r : Ready42 s) :
    ∀ᶠ H : ℕ in atTop,
      ∀ {i : Shape} {d X L : ℕ} {B : ℝ} {Q : Finset ℕ} (w : Packed H i)
        (sm : MX49.Small H B) (hm : ∀ q ∈ Q, Thin H B q)
        (hq : ∀ q ∈ Q, 1 < q) (hd : d ∈ bands Q) (a b : ℕ)
        (hx : H ≤ X) (_ : X < 2*H) (_ : 0 < L)
        (hl : 2*(L:ℝ) ≤ speed H),
      let f := w.frame sm hm hq hd
      let ax := MX66G.actual f X a b
      let g := scene f ax hx (rad63 H i d L) (bandPrimes X L) (prime63 f hl X)
      Paid H g ∧ ∀ c, ∀ hc : c ∈ g.C, Paid H (g.single hc) := by
  filter_upwards [onAux R r,MX66.slow] with H h hs
  intro i d X L B Q w sm hm hq hd a b hx hu hp hl f ax g
  have a' := aux63 f hs hl X
  refine ⟨h f ax hx hu a' w.physical.1 (rad63_le f hp) (band_size hl),?_⟩
  intro c hc
  exact h f ax hx hu (singleton63 a' hc) w.physical.1 (rad63_le f hp)
    (by intro t ht;rw [mem_singleton.mp ht];exact band_size hl c hc)

end MX68
