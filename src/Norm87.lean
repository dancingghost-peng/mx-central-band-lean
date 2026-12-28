import MergedT87
import Normalize71
open Finset Filter
noncomputable section
namespace MX87T
open MX71 (oneBox plenties scaleCost)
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
theorem whole_bound (base : Foundations43) (arith : MX86.RootInput) (refs : References42)
    (ls : MX54.LS) (sw : MX69.SiegelWalfisz) (B : ℝ) :
    ∀ᶠ H : ℕ in atTop, ∀ {e : MX48.Ax} {Q : Finset ℕ} {d X : ℕ} (_ : Prepared H e d)
        (_ : ∀ q ∈ Q, Thin H B q) (_ : ∀ q ∈ Q, 1 < q) (_ : d ∈ MX48.bands Q)
        (_ : H ≤ X) (_ : X < 2*H) (_ : ∀ q ∈ Q, X.Coprime q) (a b : Rect87) (T : Finset ℕ),
    (∀ m ∈ T, (oneBox e).m.n ≤ m ∧ m < 2*(oneBox e).m.n) →
    (∑ q ∈ MX48.band Q d, |MX69.row (oneLegs H X e a b) X q T (fun _ => 1)|) ≤ MX55.size H 200 := by
  obtain ⟨D,hd,h⟩ := singleBox71 base arith refs ls sw B
  filter_upwards [h,MX49.small B,plenties (MX53.B*D),poly_range 1200] with H h hs hD hL
  intro e Q d X w hm hq hb hx hu hX a b T hT'
  obtain ⟨f⟩ := w.ready
  let i := oneBox e
  have hT : ∀ m ∈ T, i.m.n ≤ m ∧ m ≤ 4*i.m.n := by
    intro m ht
    obtain ⟨hl,hu⟩ := hT' m ht
    dsimp [i];omega
  have hB := MX53.bp
  have hc : (∑ _m ∈ T, (1:ℝ)^2) ≤ MX53.B * (i.m.n:ℝ) := by
    have hc := card_le_card (show T ⊆ Ico i.m.n (2*i.m.n) from fun _ h => mem_Ico.mpr (hT' _ h))
    rw [Nat.card_Ico] at hc
    have hc' : (T.card:ℝ) ≤ i.m.n := by exact_mod_cast (show T.card ≤ i.m.n by omega)
    simp only [one_pow,sum_const,nsmul_eq_mul,mul_one]
    exact hc'.trans (le_mul_of_one_le_left (by positivity) (by unfold MX53.B;norm_num))
  have hl : 0 ≤ log (poly H 1200) := log_nonneg (by exact_mod_cast hL.1)
  have hp := log_pos f.h
  have hv : 0 ≤ MX69.V i d := by unfold MX69.V;positivity
  have ha := h w hm hq hb hx hu hX a b T (fun _ => 1) hT
  have hmain := ha.trans ((mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right
      (mul_le_mul (MX50.q_count Q d) hc (by positivity) (by positivity))
      (by positivity : 0 ≤ 40*log (poly H 1200)))
    (by positivity : 0 ≤ D*MX69.V i d/log H^600)).trans (le_trans (le_of_eq (by dsimp only [i];ring)) (scaleCost f (by positivity : 0 ≤ MX53.B*D) hD hL.1 hL.2)))
  exact le_of_sq_le_sq hmain (by unfold MX55.size;positivity)
end K1
end MX87T
#print axioms MX87T.K1.whole_bound
