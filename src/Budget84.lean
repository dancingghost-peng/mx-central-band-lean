import Layer84

open Finset Filter
noncomputable section
namespace MX84
open MX Real MX83
open MX19
open MX48 (Ax moduli bands band Qs low tile oriented Perm cut rough)
open MX77 (m0 breadth)
open MX55 (size)
open scoped FourierTransform ComplexConjugate Classical
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 20000
variable {H X M N m n p q r g t a b k s w v l u i j d W : ℕ}
variable {P Q S : Finset ℕ} {G A B U : ℝ}
variable {e : Ax} {y x : Four} {δ : Bool} {hw : 0<W} {κ : Key}

theorem size_price (h : MX53.Room H) :
    MX53.B * ((logScale H)^161 * size H 191 + 40*MX53.B^3*size H 18) ≤
      size H 11/2 := by
  have hp := h.pos
  have hb := MX53.bp
  have hc : 2*(MX53.B * (1+40*MX53.B^3)) ≤ logScale H ^ 7 := by
    have hx := h.mul
    apply le_trans (b:=(5*MX53.B^2)^7)
    · norm_num [MX53.B]
    exact pow_le_pow_left₀ (by positivity) hx _
  have ha : logScale H^161 * size H 191 ≤ size H 18 := by
    have ht : logScale H^161 * size H 191 = size H 30 := by
      unfold size
      rw [show (191:ℕ)=161+30 by decide,pow_add]
      field_simp
    rw [ht,size,size]
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
      (pow_le_pow_right₀ h.oneL (by decide))
  apply le_trans (mul_le_mul_of_nonneg_left (add_le_add_left ha _) (by positivity : 0≤MX53.B))
  unfold size
  rw [show (18:ℕ)=11+7 by decide,pow_add]
  field_simp
  linarith only [mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (α:=ℝ) H)]

def cap (H M N Q : ℕ) : ℝ := (H:ℝ)*((N:ℝ)/Q)/logScale H^390

theorem one_price (h : MX53.Room H) (hv : M*N ≤ H) (hq : 0<q) :
    (1:ℝ)/4 * √(2*q*((M:ℝ)*logScale H)*(4*cap H M N q)) ≤ size H 191 := by
  have hp := h.pos
  have hs : (M:ℝ)*N ≤ H := by exact_mod_cast hv
  rw [show (1:ℝ)/4=4⁻¹ by norm_num,inv_mul_le_iff₀ (by norm_num)]
  apply Real.sqrt_le_iff.mpr
  refine ⟨by unfold size;positivity,?_⟩
  have h₁ : (1:ℝ) ≤ logScale H^7 := one_le_pow₀ h.oneL
  unfold cap size
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α:=ℝ) H),
    mul_le_mul_of_nonneg_left h₁ (sq_nonneg (H:ℝ)),sq_nonneg (H:ℝ)]

end MX84

