import Grid71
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
variable {i : Shape} {e : MX48.Ax} {u : Bool} {h : ℤ} {t z : UVJ}

def half (H X : ℕ) (e : MX48.Ax) (a b : Four) (u : Bool) (q : ℕ) :=
  MX69.row (MX69.legs H X e a b u) X q (outer H e a b) (fun _ => 1)

theorem half_bound (base : Foundations43) (arith : Arithmetic47) (refs : References42)
    (ls : MX54.LS) (sw : MX69.SiegelWalfisz) (B : ℝ) :
    ∀ᶠ H : ℕ in atTop, ∀ {e : MX48.Ax} {Q : Finset ℕ} {d X : ℕ} (_ : Witness H e)
        (_ : ∀ q ∈ Q, Thin H B q) (_ : ∀ q ∈ Q, 1 < q) (_ : d ∈ MX48.bands Q)
        (_ : H ≤ X) (_ : X < 2*H) (_ : ∀ q ∈ Q, X.Coprime q) (a b : Four) (u : Bool),
    (∑ q ∈ MX48.band Q d, |half H X e a b u q|) ≤ MX55.size H 200 := by
  obtain ⟨D,hd,h⟩ := box71 base arith refs ls sw B
  filter_upwards [h,MX49.small B,plenties D,poly_range 1200] with H h hs hD hL
  intro e Q d X w hm hq hb hx hu hX a b u
  obtain ⟨f⟩ := w.make u hs hm hq hb
  let i := box e u
  let T := outer H e a b
  have hT : ∀ m ∈ T, i.m.n ≤ m ∧ m ≤ 4*i.m.n := by
    intro m ht
    have h' : i.m.n ≤ m ∧ m < 2*i.m.n :=
      mem_Ico.mp (mem_filter.mp (mem_filter.mp ht).1).1
    omega
  have hc : (∑ _m ∈ T, (1:ℝ)^2) ≤ i.m.n := by
    have h₀ : T ⊆ Ico i.m.n (2*i.m.n) := fun m ht => (mem_filter.mp (mem_filter.mp ht).1).1
    have h₁ := card_le_card h₀
    rw [Nat.card_Ico] at h₁
    simp only [one_pow,sum_const,nsmul_eq_mul,mul_one]
    exact_mod_cast (show T.card ≤ i.m.n by omega)
  have hl : 0 ≤ log (poly H 1200) := log_nonneg (by exact_mod_cast hL.1)
  have hp := log_pos f.h
  have hv : 0 ≤ MX69.V i d := by unfold MX69.V;positivity
  have ha := h w hm hq hb hx hu hX a b u T (fun _ => 1) hT
  have hmain := ha.trans ((mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right
      (mul_le_mul (MX50.q_count Q d) hc (by positivity) (by positivity))
      (by positivity : 0 ≤ 40*log (poly H 1200)))
    (by positivity : 0 ≤ D*MX69.V i d/log H^600)).trans (scaleCost f hd hD hL.1 hL.2))
  exact le_of_sq_le_sq hmain (by unfold MX55.size;positivity)
end MX71
