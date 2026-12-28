import Frame57
open Finset Filter
noncomputable section
namespace MX57
open MX MX18 MX19 MX19.Estimate MX48 MX49 MX50
open scoped FourierTransform ContDiff Classical
set_option autoImplicit false
set_option maxHeartbeats 11000000
set_option maxRecDepth 22000
open Real
open MX19.Estimate.Spec
variable {t z b v : ℝ}
structure SpecBox (t z b v : ℝ) : Prop extends TBox t z b v where
  ram : SpecSide z b

theorem loss57 (box : SpecBox t z b v) :
    MX19.loss z (z+b-1/2) ≤ -61/6400 := by
  obtain ⟨hz,hf,_,_,_⟩ := lengths box.toTBox
  have h₁ := box.ram
  unfold SpecSide at h₁
  have hz' := box.loJ
  unfold MX19.loss
  simp only [max_def]
  split_ifs <;> linarith

theorem power57 (box : SpecBox t z b v) (f u d l : ℝ)
    (hf : f = z+b-1/2) (hd : 0 ≤ d) (hd' : d ≤ f+z)
    (hu : u ≤ 2*f) (hc : u ≤ f+max (d-z) 0) :
    spectralExponent z b f u d l ≤ -61/6400 - max (l-(f+z)) 0 := by
  have hp : 0 ≤ f := by linarith [(lengths box.toTBox).2.1]
  let e := max (l-(f+z)) 0
  have he : 0 ≤ e := le_max_right _ _
  have he' : l-(f+z) ≤ e := le_max_left _ _
  have h₁ : (u+l)/2-b+7/64*max (2*(f+z)-d-l) 0 ≤
      max (3*z/2+f/2-1/2) (3*z/2-1/2+7/64*(f+z)) + e/2 := by
    rcases le_total (2*(f+z)-d-l) 0 with h|h
    · rw [max_eq_right h]; exact le_trans (by linarith : _ ≤ 3*z/2+f/2-1/2+e/2)
        (add_le_add_left (le_max_left _ _) _)
    rw [max_eq_left h]
    rcases le_total d z with hdz|hdz
    · rw [max_eq_right (sub_nonpos.mpr hdz)] at hc
      exact le_trans (by linarith : _ ≤ 3*z/2-1/2+7/64*(f+z)+e/2)
        (add_le_add_left (le_max_right _ _) _)
    · rw [max_eq_left (sub_nonneg.mpr hdz)] at hc
      exact le_trans (by linarith : _ ≤ 3*z/2+f/2-1/2+e/2)
        (add_le_add_left (le_max_left _ _) _)
  have h₂ : max ((u+max l (f+d)-2*z)/2) 0 ≤ max (2*f-z/2) 0 + e/2 := by
    refine max_le ?_ (by linarith [le_max_right (2*f-z/2) 0])
    have h : max l (f+d) ≤ 2*f+z+e := max_le (by linarith) (by linarith)
    linarith [le_max_left (2*f-z/2) 0]
  have hb := loss57 box
  rw [← hf,MX19.loss] at hb
  unfold spectralExponent
  unfold e at *
  linarith only [h₁,h₂,hb]
theorem widened57 {t z b v : ℝ} (box : SpecBox t z b v) (f u d l e : ℝ)
    (hf : f = z+b-1/2) (he : 0 ≤ e) (hd : 0 ≤ d) (hd' : d ≤ f+z+e)
    (hl : l ≤ f+z+e) (hu : u ≤ 2*f+2*e) (hc : u ≤ f+e+max (d-z) 0) :
    (u+l)/2 - b + (7/64)*max (2*(f+z)-d-l) 0 +
      max (1/4-z) 0 + max ((u+max l (f+d)-2*z)/2) 0 ≤ -61/6400 + 3*e := by
  have hp : 0 ≤ f := by linarith [(lengths box.toTBox).2.1]
  have hz : 0 ≤ z := by linarith [box.loJ]
  let D := min d (f+z)
  let L := min l (f+z)
  have hD : d ≤ D+e := by unfold D; rw [← min_add_add_right]; exact le_min (by linarith) hd'
  have hL : l ≤ L+e := by unfold L; rw [← min_add_add_right]; exact le_min (by linarith) hl
  have h₁ : max (d-z) 0 ≤ max (D-z) 0 + e :=
    max_le (by linarith [le_max_left (D-z) 0]) (by linarith [le_max_right (D-z) 0])
  have hb := power57 box f (u-2*e) D L hf (le_min hd (by linarith))
    (min_le_right _ _) (by linarith) (by linarith)
  rw [spectralExponent,max_eq_right (show L-(f+z) ≤ 0 by
    exact sub_nonpos.mpr (min_le_right _ _))] at hb
  have h₂ : max (2*(f+z)-d-l) 0 ≤ max (2*(f+z)-D-L) 0 :=
    max_le_max (by linarith [show D ≤ d from min_le_left _ _,show L ≤ l from min_le_left _ _]) le_rfl
  have h₃ : max l (f+d) ≤ max L (f+D) + e :=
    max_le (by linarith [le_max_left L (f+D)]) (by linarith [le_max_right L (f+D)])
  have h₄ : max ((u+max l (f+d)-2*z)/2) 0 ≤
      max ((u-2*e+max L (f+D)-2*z)/2) 0 + 3*e/2 :=
    max_le (by linarith [le_max_left ((u-2*e+max L (f+D)-2*z)/2) 0])
      (by linarith [le_max_right ((u-2*e+max L (f+D)-2*z)/2) 0])
  linarith only [hL,h₂,h₄,hb]
structure Sizes57 (D : Finset ℕ) (H P r : ℕ) (J B₀ F₀ Y Z b e : ℝ) where
  t : ℝ
  z : ℝ
  v : ℝ
  u : ℝ
  d : ℝ
  l : ℝ
  box : SpecBox t z b v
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
theorem printed57 {H P r : ℕ} {J B₀ F₀ Y Z b e : ℝ} {D : Finset ℕ}
    (hh : 1 ≤ (H:ℝ)) (s : Sizes57 D H P r J B₀ F₀ Y Z b e) :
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
  have w := widened57 box f u d l e rfl he hd hd' hl hu hc
  unfold printed
  have gn : 0 ≤ exceptional (h^l) (h^d) (B₀*F₀) := by unfold exceptional; positivity
  apply (mul_le_mul (mul_le_mul (mul_le_mul a c (by positivity) (by positivity))
    p (by positivity) (by positivity)) g gn (by positivity)).trans
  rw [mul_assoc 2,← Real.rpow_add hh',mul_mul_mul_comm 2 _ 3,← Real.rpow_add hh',
    mul_mul_mul_comm (2*3) _ 2,← Real.rpow_add hh']
  apply mul_le_mul (by norm_num) _ (by positivity) (by positivity)
  exact Real.rpow_le_rpow_of_exponent_le hh (by linarith only [w,he])

end MX57
