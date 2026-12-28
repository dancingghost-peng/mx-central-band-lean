import Mid70
import Route70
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

theorem finite70 (base : Foundations43) (arith : Arithmetic47) (refs : References42)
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
          (D*MX69.V i d/Real.log H^600 + (residual H X d i F).re) := by
  obtain ⟨D,hd,h⟩ := route70 base arith refs ls sw B
  obtain ⟨D',_,g⟩ := off70 base arith refs B
  refine ⟨D+1,by positivity,?_⟩
  filter_upwards [h,g,MX52A.prep (le_refl MX52.order),poly_range 1200,
    grow (by norm_num : (0:ℝ) < 53/100) 1 600] with H h g p hL ht
  intro e Q d X w hm hq hb hx hu hX a a' u T b hT i F S C
  obtain ⟨f⟩ := (g w hm hq hb hx hu a a' u).1
  have he := h w hm hq hb hx hu hX a a' u T b hT
  have hv : Real.log H^600 ≤ MX69.V i d := by
    rw [one_mul,Real.rpow_zero,mul_one] at ht
    exact ht.trans (volume f)
  have h0 : 0 < Real.log H := Real.log_pos f.h
  have h1 := (le_div_iff₀ (by positivity : 0 < Real.log H^600)).mpr
    (show 1*Real.log H^600 ≤ MX69.V i d by simpa)
  have h2 : (MX69.collect H X d i F middle).re - (residual H X d i F).re ≤ 1 := by
    rw [←Complex.sub_re]
    exact (Complex.re_le_norm _).trans
      (mid70 f p (pcard f a a') hL.1 hL.2)
  have hc : 0 ≤ Real.log C := Real.log_nonneg (by exact_mod_cast (show 1 ≤ C from hL.1))
  apply he.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  change D*MX69.V i d / Real.log H^600 + (MX69.collect H X d i F middle).re ≤ _
  rw [add_mul D,one_mul,add_div]
  linarith
end MX70
