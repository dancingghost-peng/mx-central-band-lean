import OneBound71
import Multiplicity71
import Normalize71
open Finset Filter
noncomputable section
namespace MX71
open MX MX66 MX66G MX66J
open MX48 (Qs)
open scoped FourierTransform Classical
set_option autoImplicit false
set_option maxHeartbeats 5000000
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

namespace K1
def whole (H X : ℕ) (e : MX48.Ax) (a b : Four) (q : ℕ) :=
  let D := prods H e a b
  MX69.row (oneLegs H X e a b) X q (D.image pk) (mult D)

theorem whole_bound (base : Foundations43) (arith : Arithmetic47) (refs : References42)
    (ls : MX54.LS) (sw : MX69.SiegelWalfisz) (B : ℝ) :
    ∀ᶠ H : ℕ in atTop, ∀ {e : MX48.Ax} {Q : Finset ℕ} {d X : ℕ} (_ : Single H e)
        (_ : ∀ q ∈ Q, Thin H B q) (_ : ∀ q ∈ Q, 1 < q) (_ : d ∈ MX48.bands Q)
        (_ : H ≤ X) (_ : X < 2*H) (_ : ∀ q ∈ Q, X.Coprime q) (a b : Four),
    (∑ q ∈ MX48.band Q d, |whole H X e a b q|) ≤ MX55.size H 200 := by
  obtain ⟨D,hd,h⟩ := singleBox71 base arith refs ls sw B
  filter_upwards [h,MX49.small B,plenties (MX53.B*D),poly_range 1200] with H h hs hD hL
  intro e Q d X w hm hq hb hx hu hX a b
  obtain ⟨f⟩ := w.make hs hm hq hb
  let i := oneBox e
  let D₀ := prods H e a b
  let T := D₀.image pk
  have hT : ∀ m ∈ T, i.m.n ≤ m ∧ m ≤ 4*i.m.n := by
    intro m ht
    obtain ⟨p,hp,rfl⟩ := mem_image.mp ht
    exact (weights a b hp).1
  have hc : (∑ m ∈ T, mult D₀ m ^ 2) ≤ MX53.B * (i.m.n:ℝ) := mass f a b
  have hB := MX53.bp
  have hl : 0 ≤ log (poly H 1200) := log_nonneg (by exact_mod_cast hL.1)
  have hp := log_pos f.h
  have hv : 0 ≤ MX69.V i d := by unfold MX69.V;positivity
  have ha := h w hm hq hb hx hu hX a b T (mult D₀) hT
  have hmain := ha.trans ((mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right
      (mul_le_mul (MX50.q_count Q d) hc (by positivity) (by positivity))
      (by positivity : 0 ≤ 40*log (poly H 1200)))
    (by positivity : 0 ≤ D*MX69.V i d/log H^600)).trans (le_trans (le_of_eq (by dsimp only [i];ring)) (scaleCost f (by positivity : 0 ≤ MX53.B*D) hD hL.1 hL.2)))
  exact le_of_sq_le_sq hmain (by unfold MX55.size;positivity)
end K1
end MX71
