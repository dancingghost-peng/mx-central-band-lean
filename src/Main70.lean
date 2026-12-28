import Charge70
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

def dual (H X d : ℕ) (i : Shape) (F : Finset UVJ) :=
  ∑ c ∈ bandPrimes X (poly H 1200), ∑ h ∈ shortModes H i d, centerSquare F i X d c h

def cross (H X d : ℕ) (i : Shape) (F : Finset UVJ) :=
  ∑ c ∈ bandPrimes X (poly H 1200), ∑ h ∈ shortModes H i d, centerLine F i X d c h

theorem bothCenters (H X d : ℕ) (i : Shape) (F : Finset UVJ) :
    residual H X d i F = dual H X d i F - 2*cross H X d i F := by
  simp only [residual,centralMode,dual,cross,mul_sum,sum_sub_distrib]

theorem dual70 (f : Frame H (box e u) d) (dv : MX50.Divs H) (ht : Tiny H)
    (hx : H ≤ X) (hu : X < 2*H) (a b : Four) :
    Real.log H^600 * ‖dual H X d (box e u) (MX69.legs H X e a b u)‖ ≤
      MX69.V (box e u) d := by
  have hf : (MX69.legs H X e a b u).card ≤ (box e u).n.n := by
    rw [MX69.legs,card_product]
    exact Nat.mul_le_mul (partSize ..) (coreSize ..)
  have he : ((shortModes H (box e u) d).card:ℝ) ≤ 2*MX48.cut H := by
    rw [shortModes,MX49.Tile.card_freq,Nat.cast_mul,Nat.cast_ofNat]
    have hp : 0 ≤ MX48.cut H := by unfold MX48.cut;positivity
    exact mul_le_mul_of_nonneg_left ((Nat.cast_le.mpr f.first_info.2.2.2.1).trans
      (Nat.floor_le hp)) (by positivity)
  have hc : 0 ≤ cost H (box e u) d := by unfold cost fee MX50.T;positivity
  apply le_trans _ (fee_bound f ht)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (norm_sum_le _ _).trans
  have hp : 0 ≤ MX48.cut H := by unfold MX48.cut;positivity
  apply le_trans _ (mul_le_mul_of_nonneg_right (MX69.aux_count H X) (by positivity))
  rw [←nsmul_eq_mul,←sum_const]
  refine sum_le_sum fun c h => ?_
  apply (norm_sum_le _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right he hc)
  rw [←nsmul_eq_mul,←sum_const]
  exact sum_le_sum fun k hk => charge f dv hf hx hu (mem_filter.mp h).2.1.pos hk

theorem main70 (base : Foundations43) (arith : Arithmetic47) (refs : References42)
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
          (D*MX69.V i d/Real.log H^600 - 2*(cross H X d i F).re) := by
  obtain ⟨D,hd,h⟩ := finite70 base arith refs ls sw B
  refine ⟨D+1,by positivity,?_⟩
  filter_upwards [h,tiny,MX50.divs,MX49.small B,poly_range 1200] with H h hg dv hs hL
  intro e Q d X w hm hq hb hx hu hX a a' u T b hT i F S C
  obtain ⟨f⟩ := w.make u hs hm hq hb
  have he := h w hm hq hb hx hu hX a a' u T b hT
  have h0 : 0 < Real.log H := Real.log_pos f.h
  have h2 : (dual H X d i F).re ≤ MX69.V i d / Real.log H^600 :=
    (Complex.re_le_norm _).trans ((le_div_iff₀' (by positivity)).mpr (dual70 f dv hg hx hu a a'))
  have hc : 0 ≤ Real.log C := Real.log_nonneg (by exact_mod_cast (show 1 ≤ C from hL.1))
  apply he.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  change D*MX69.V i d / Real.log H^600 + (residual H X d i F).re ≤ _
  rw [bothCenters,Complex.sub_re,show ((2:ℂ)*cross H X d i F).re =
      2*(cross H X d i F).re by simp [two_mul],add_mul D,one_mul,add_div]
  linarith
end MX70
