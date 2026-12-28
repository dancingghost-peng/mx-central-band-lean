import Compare26
open Finset
noncomputable section
namespace MX48
open MX MX19
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

open MX19.Estimate MX19.Estimate.Spec
variable {h : ℝ}
theorem plus_pow (hh : 1 ≤ h) {x u a : ℝ} (ha : 0 ≤ a)
    (hx : x ≤ h^(u+a)) : 1+x ≤ 2*h^(max u 0+a) := by
  have hu := Real.one_le_rpow hh (add_nonneg (le_max_right u 0) ha)
  have hv := hx.trans (Real.rpow_le_rpow_of_exponent_le hh
    (add_le_add_left (le_max_left u 0) a))
  linarith
theorem double_sqrt (hh : 1 ≤ h) {x u a : ℝ} (ha : 0 ≤ a)
    (hx : x ≤ 2*h^(u+2*a)) :
    1+Real.sqrt x ≤ 3*h^(max (u/2) 0+a) := by
  have hp : 0 < h := by linarith
  have hu := Real.one_le_rpow hh (add_nonneg (le_max_right (u/2) 0) ha)
  have hv : Real.sqrt x ≤ 2*h^(max (u/2) 0+a) := by
    rw [Real.sqrt_le_left (by positivity),mul_pow,← Real.rpow_mul_natCast hp.le]
    apply hx.trans
    apply mul_le_mul (by norm_num) _ (by positivity) (by positivity)
    apply Real.rpow_le_rpow_of_exponent_le hh
    push_cast
    linarith [le_max_left (u/2) 0]
  linarith
structure Sizes (D : Finset ℕ) (H P r : ℕ) (J B₀ F₀ Y Z b e : ℝ) where
  t : ℝ
  z : ℝ
  v : ℝ
  u : ℝ
  d : ℝ
  l : ℝ
  box : Box t z b v
  he : 0 ≤ e
  hd : 0 ≤ d
  hd' : d ≤ z+b-1/2+z+e
  hl : l ≤ z+b-1/2+z+e
  hu : u ≤ 2*(z+b-1/2)+2*e
  hc : u ≤ z+b-1/2+e+max (d-z) 0
  ht : (H:ℝ)^(z-e) ≤ J
  hp : (H:ℝ)^(2*z-2*e) ≤ P
  hr : (r:ℝ) ≤ (H:ℝ)^(z+b-1/2+e)
  hs : (D.card:ℝ) ≤ (H:ℝ)^u
  hy : Y = (H:ℝ)^l
  hz : Z = (H:ℝ)^d
  hn : 0 ≤ B₀*F₀
  hb : B₀*F₀ ≤ (H:ℝ)^(2*(z+b-1/2+z)+2*e)
theorem printed_bound {H P r : ℕ} {J B₀ F₀ Y Z b e : ℝ} {D : Finset ℕ}
    (hh : 1 ≤ (H:ℝ)) (s : Sizes D H P r J B₀ F₀ Y Z b e) :
    printed D H P r J B₀ F₀ Y Z ≤ 12*(H:ℝ)^(b-61/6400+6*e) := by
  obtain ⟨t,z,v,u,d,l,box,he,hd,hd',hl,hu,hc,ht,hp,hr,hs,rfl,rfl,hn,hb⟩ := s
  let h : ℝ := H
  let f := z+b-1/2
  have hh' : 0 < h := by unfold h; linarith
  have hj : 0 < J := lt_of_lt_of_le (by change 0 < h^_; positivity) ht
  have hP : 0 < (P:ℝ) := lt_of_lt_of_le (by change 0 < h^_; positivity) hp
  have a : 1+Real.sqrt (Real.sqrt h)/J ≤ 2*h^(max (1/4-z) 0+e) := by
    apply plus_pow hh he
    rw [Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,← Real.rpow_mul hh'.le]
    apply (div_le_div_of_nonneg_left (by positivity) (by positivity) ht).trans
    rw [← Real.rpow_sub hh']
    exact le_of_eq (by congr 1; ring)
  have c : Real.sqrt (D.card*h^l) ≤ h^((u+l)/2) := by
    apply (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ h^l))).trans
    rw [← Real.rpow_add hh',Real.sqrt_eq_rpow,← Real.rpow_mul hh'.le]
    exact le_of_eq (by congr 1; ring)
  have q : h^l+r*h^d ≤ 2*h^(max l (f+d)+e) := by
    have h₁ := Real.rpow_le_rpow_of_exponent_le hh
      ((le_max_left l (f+d)).trans (le_add_of_nonneg_right he))
    have h₂ : (r:ℝ)*h^d ≤ h^(max l (f+d)+e) := by
      apply (mul_le_mul_of_nonneg_right hr (by positivity : 0 ≤ h^d)).trans
      rw [← Real.rpow_add hh']
      exact Real.rpow_le_rpow_of_exponent_le hh (by unfold f; linarith [le_max_right l (z+b-1/2+d)])
    rw [two_mul]
    exact add_le_add h₁ h₂
  have p : 1 + Real.sqrt (D.card*(h^l+r*h^d)/P) ≤
      3*h^(max ((u+max l (f+d)-2*z)/2) 0+3*e/2) := by
    apply double_sqrt hh (by positivity)
    apply (div_le_div₀ (by positivity) (mul_le_mul hs q (by positivity) (by positivity))
      (by positivity) hp).trans
    rw [mul_left_comm,← Real.rpow_add hh',mul_div_assoc,← Real.rpow_sub hh']
    exact le_of_eq (by congr 2; ring)
  have g : exceptional (h^l) (h^d) (B₀*F₀) ≤
      2*h^(7/64*max (2*(f+z)-d-l) 0+7/32*e) := by
    rw [mul_max_of_nonneg (2*(f+z)-d-l) 0 (by norm_num : (0:ℝ) ≤ 7/64),mul_zero]
    apply plus_pow hh (by positivity)
    apply (Real.rpow_le_rpow (div_nonneg hn (by positivity : 0 ≤ h^d*h^l))
      (div_le_div_of_nonneg_right hb (by positivity)) (by norm_num : (0:ℝ) ≤ 7/64)).trans
    rw [← Real.rpow_add hh',← Real.rpow_sub hh',← Real.rpow_mul hh'.le]
    exact le_of_eq (by unfold f; congr 1; ring)
  have w := widened23 box f u d l e rfl he hd hd' hl hu hc
  unfold printed
  have gn : 0 ≤ exceptional (h^l) (h^d) (B₀*F₀) := by unfold exceptional; positivity
  apply (mul_le_mul (mul_le_mul (mul_le_mul a c (by positivity) (by positivity))
    p (by positivity) (by positivity)) g gn (by positivity)).trans
  rw [mul_assoc 2,← Real.rpow_add hh',mul_mul_mul_comm 2 _ 3,← Real.rpow_add hh',
    mul_mul_mul_comm (2*3) _ 2,← Real.rpow_add hh']
  apply mul_le_mul (by norm_num) _ (by positivity) (by positivity)
  exact Real.rpow_le_rpow_of_exponent_le hh (by linarith only [w,he])
end MX48
