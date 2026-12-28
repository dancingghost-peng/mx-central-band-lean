import Diag70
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

open Real
open MX53 (B)
variable {i : Shape} {e : MX48.Ax} {u : Bool}
def Save (H : ℕ) : Prop :=
    110*B^2 * Real.log H^1800 * (H:ℝ)^(501/1000+1/10000:ℝ) ≤ (H:ℝ)^(53/100:ℝ)

theorem save : ∀ᶠ H in atTop, Save H :=
  grow (by norm_num : (501/1000+1/10000:ℝ) < 53/100) (110*B^2) 1800

theorem scalar (f : Frame H i d) (budget : Save H) :
    Real.log H^600*(2*Real.log H^1200*(i.n.n*(B^2*(55*i.m.n*MX50.T H)))) ≤ MX69.V i d := by
  have hp := (Qs d).pos
  have hq : ((Qs d).n:ℝ) ≤ (H:ℝ)^(501/1000:ℝ) := by
    rw [← logb_le_iff_le_rpow f.h (by positivity)]
    exact f.q.2.trans (by unfold MX49.ε; norm_num)
  have hh := zero_lt_one.trans f.h
  have h : 110*B^2*Real.log H^1800*((Qs d).n*MX50.T H) ≤ i.n.n := by
    have hs := le_trans budget (sandwich f).2
    rw [Real.rpow_add hh] at hs
    apply le_trans _ hs
    unfold MX50.T
    gcongr
  rw [MX69.V,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  apply le_trans _ (show (i.m.n:ℝ)*(i.n.n:ℝ)*i.n.n ≤ i.m.n*(i.n.n:ℝ)^2 by apply le_of_eq;ring)
  apply le_trans _ (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (i.m.n:ℝ)*i.n.n))
  rw [show 1800=600+1200 by decide,pow_add]
  apply le_of_eq
  ring

theorem diag70 (f : Frame H (box e u) d) (a b : Four)
    (divs : MX50.Divs H) (budget : Save H) (hu : X < 2*H) :
    Real.log H^600*‖MX69.collect H X d (box e u) (MX69.legs H X e a b u) diagonal‖ ≤
      MX69.V (box e u) d := by
  let i := box e u
  let F := MX69.legs H X e a b u
  have hc : F.card ≤ i.n.n := by
    unfold F MX69.legs
    rw [card_product]
    exact Nat.mul_le_mul (partSize ..) (coreSize ..)
  have hn : ∀ t ∈ F, 1 < pn t ∧ (pn t).Coprime X := by
    intro t ht
    obtain ⟨hp,hj⟩ := mem_product.mp ht
    obtain ⟨⟨lp,_⟩,_,xp⟩ := partOK a b u hp
    obtain ⟨_,bj,_,xj⟩ := bounds hj
    exact ⟨bj.trans_le (Nat.le_mul_of_pos_left _ (i.k.pos.trans_le lp)),xp.mul_left xj⟩
  have ht := one_aux f divs hu (MX69.physical f a b) hc hn
  have hg : 0 ≤ MX50.T H := by unfold MX50.T; positivity
  apply le_trans _ (scalar f budget)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [MX69.collect]
  apply (norm_sum_le _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right (MX69.aux_count H X) (by positivity))
  rw [←nsmul_eq_mul,←sum_const]
  exact sum_le_sum fun _ _ => ht
end MX70
