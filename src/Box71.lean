import Center71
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

theorem box71 (base : Foundations43) (arith : Arithmetic47) (refs : References42)
    (ls : MX54.LS) (sw : MX69.SiegelWalfisz) (B : ℝ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ H : ℕ in atTop,
      ∀ {e : MX48.Ax} {Q : Finset ℕ} {d X : ℕ} (_ : Witness H e)
        (_ : ∀ q ∈ Q, Thin H B q) (_ : ∀ q ∈ Q, 1 < q) (_ : d ∈ MX48.bands Q)
        (_ : H ≤ X) (_ : X < 2*H) (_ : ∀ q ∈ Q, X.Coprime q)
        (a a' : Four) (u : Bool) (T : Finset ℕ) (b : ℕ → ℝ),
        (∀ m ∈ T, (box e u).m.n ≤ m ∧ m ≤ 4*(box e u).m.n) →
        let i := box e u
        let F := MX69.legs H X e a a' u
        let S := MX48.band Q d
        let C := poly H 1200
        (∑ q ∈ S, |MX69.row F X q T b|)^2 ≤
          S.card * (∑ m ∈ T, b m^2) * (40*Real.log C) *
          (D*MX69.V i d/Real.log H^600) := by
  obtain ⟨D,hd,h⟩ := MX70.main70 base arith refs ls sw B
  refine ⟨D+2,by positivity,?_⟩
  filter_upwards [h,center71 refs.weil,MX49.small B,poly_range 1200] with H h g hs hL
  intro e Q d X w hm hq hb hx hu hX a a' u T b hT i F S C
  obtain ⟨f⟩ := w.make u hs hm hq hb
  have he := h w hm hq hb hx hu hX a a' u T b hT
  have h0 : 0 < Real.log H := Real.log_pos f.h
  have hh : -(MX70.cross H X d i F).re ≤ MX69.V i d/Real.log H^600 := by
    apply (neg_le_abs _).trans
    apply (Complex.abs_re_le_norm _).trans
    exact (le_div_iff₀' (by positivity)).mpr (g f (w.physical u).1 hx hu a a')
  have hc : 0 ≤ Real.log C := Real.log_nonneg (by exact_mod_cast (show 1 ≤ C from hL.1))
  apply he.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  change D*MX69.V i d / Real.log H^600 - 2*(MX70.cross H X d i F).re ≤ _
  rw [add_mul D,add_div,mul_div_assoc (2:ℝ)]
  linarith
end MX71
