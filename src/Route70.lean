import Rate70
open Finset Filter
noncomputable section
namespace MX70
open MX MX66 MX66G MX66J
open MX48 (Qs)
open scoped FourierTransform Classical
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
variable {H d X q n k j c L : ℕ} {s : MX66.Scene} {r : ℤ}

open MX19.Estimate.Spec Real
variable {i : Shape} {e : MX48.Ax} {u : Bool}

theorem merge {D V Z l : ℝ} {O J W : ℂ} (hl : 1 ≤ l) (hv : 0 ≤ V)
    (hz : Z = 16000*MX53.B^4*V/l^2798)
    (ho : l^600 * ‖O‖ ≤ D*V) (hj : l^600 * ‖J‖ ≤ V) :
    Z+(O+(J+W)).re ≤ ((16000*MX53.B^4+D+1)*V/l^600+W.re) := by
  have hp : 0 < l := by linarith
  have hz' : Z ≤ 16000*MX53.B^4*V/l^600 := by
    rw [hz]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_right₀ hl (by decide))
  have ho' : O.re ≤ D*V/l^600 := (Complex.re_le_norm _).trans
    ((le_div_iff₀' (by positivity)).mpr ho)
  have hj' : J.re ≤ V/l^600 := (Complex.re_le_norm _).trans
    ((le_div_iff₀' (by positivity)).mpr hj)
  simp only [Complex.add_re]
  rw [add_mul,one_mul,add_mul,add_div,add_div]
  linarith

theorem route70 (base : Foundations43) (arith : Arithmetic47) (refs : References42)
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
          (D*MX69.V i d/Real.log H^600 + (MX69.collect H X d i F middle).re) := by
  obtain ⟨D,hd,h⟩ := off70 base arith refs B
  refine ⟨16000*MX53.B^4+D+1,by positivity,?_⟩
  filter_upwards [h,MX69.first69 ls sw,save,MX50.divs,poly_range 1200,
    (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually
      (eventually_ge_atTop 1)] with H h hf hg hτ hL hl
  intro e Q d X w hm hq hb hx hu hX a a' u T b hT i F S C
  obtain ⟨⟨f⟩,ho⟩ := h w hm hq hb hx hu a a' u
  have he := hf f hx hu a a' T b hT hq hX
  dsimp only at he
  rw [detach] at he
  apply he.trans
  have hc : 0 ≤ Real.log C := Real.log_nonneg (by exact_mod_cast (show 1 ≤ C from hL.1))
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hv : 0 ≤ MX69.V i d := by unfold MX69.V;positivity
  exact merge hl hv rfl ho (diag70 f a a' hτ hg hu)
end MX70
