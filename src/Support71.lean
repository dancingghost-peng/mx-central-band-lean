import Strand70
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

theorem labels {a b : Four} (ht : t ∈ MX69.legs H X e a b u) :
    (box e u).n.n ≤ pn t ∧ pn t ≤ 4*(box e u).n.n ∧
    MX48.rough (MX48.cut H) (pn t) ∧ (pn t).Coprime X := by
  obtain ⟨hp,hj⟩ := mem_product.mp ht
  obtain ⟨⟨lp,up⟩,rp,xp⟩ := partOK a b u hp
  obtain ⟨⟨lj,uj⟩,_,rj,xj⟩ := bounds hj
  exact ⟨Nat.mul_le_mul lp lj, (Nat.mul_le_mul up.le uj.le).trans
    (by unfold Shape.n; apply le_of_eq;ring), MX53.rough_prod rp rj,xp.mul_left xj⟩

theorem mask {a b : Four} (f : Frame H (box e u) d) (hx : H ≤ X) (hu : X < 2*H)
    (hL : 2*(poly H 1200:ℝ) ≤ speed H) (hc : c ∈ bandPrimes X (poly H 1200))
    (hz : z ∈ MX69.legs H X e a b u) :
    (0 < pn z*X ∧ pn z*X ≤ H^8) ∧ (0 < pn z*X*c ∧ pn z*X*c ≤ H^8) := by
  have hb := f.big
  have cp := (mem_filter.mp hc).2.1.pos
  have cl : c ≤ H := by
    have h : (c:ℝ) ≤ 2*(poly H 1200:ℝ) := by
      exact_mod_cast (mem_Icc.mp (mem_filter.mp hc).1).2
    have he : (c:ℝ) ≤ H := (h.trans hL).trans
      ((rpow_le_rpow_of_exponent_le f.h.le (by norm_num : (1/1000000000:ℝ) ≤ 1)).trans_eq
        (rpow_one _))
    exact_mod_cast he
  have ht := labels hz
  have zp := (box e u).n.pos.trans_le ht.1
  have hl : (box e u).n.n ≤ H := (Nat.le_mul_of_pos_left _ (box e u).m.pos).trans f.vol
  have zc : pn z ≤ 4*H := ht.2.1.trans (Nat.mul_le_mul_left _ hl)
  have xp : 0 < X := by omega
  have hi : pn z*X*c ≤ H^8 := by
    apply (Nat.mul_le_mul (Nat.mul_le_mul zc hu.le) cl).trans
    rw [show 4*H*(2*H)*H = 8*H^3 by ring,show 8=5+3 by decide,pow_add]
    exact Nat.mul_le_mul_right _ ((show 5+3 ≤ 4^5 by decide).trans (Nat.pow_le_pow_left hb _))
  exact ⟨⟨by positivity,(Nat.le_mul_of_pos_right _ cp).trans hi⟩,by positivity,hi⟩

theorem convex {x y : ℂ} {R : ℝ} (hc : c.Prime) (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) :
    ‖(c:ℂ)⁻¹*x + (c:ℂ)⁻¹*((c-1:ℕ):ℂ)⁻¹*y‖ ≤ R := by
  have ha : (2:ℝ) ≤ c := by exact_mod_cast hc.two_le
  have hb : (1:ℝ) ≤ (↑(c-1:ℕ):ℝ) := by exact_mod_cast (show 1 ≤ c-1 by have := hc.two_le;omega)
  have h₁ := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<2) ha
  have h₂ := inv_le_one_of_one_le₀ hb
  rw [one_div] at h₁
  apply (norm_add_le _ _).trans
  simp only [norm_mul,norm_inv,Complex.norm_natCast]
  have h₃ := (mul_le_of_le_one_right (by positivity : 0 ≤ (c:ℝ)⁻¹) h₂).trans h₁
  exact (add_le_add (mul_le_mul h₁ hx (norm_nonneg _) (by norm_num))
    (mul_le_mul h₃ hy (norm_nonneg _) (by norm_num))).trans (by linarith)

theorem pool {ι : Type} (s : Finset ι) {w : ι → ℂ} {A R : ℝ}
    (hc : (s.card:ℝ) ≤ A) (hr : 0 ≤ R) (h : ∀ t ∈ s, ‖w t‖ ≤ R) :
    ‖∑ t ∈ s, w t‖ ≤ A*R := by
  apply (norm_sum_le _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right hc hr)
  rw [←nsmul_eq_mul,←sum_const]
  exact sum_le_sum h
end MX71
