import Main49
import Sign49
open Finset Filter
noncomputable section
namespace MX49
open MX MX19 MX18 MX48
open scoped Classical ContDiff
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
open Real MeasureTheory FourierTransform MX19.Estimate
open scoped FourierTransform SchwartzMap

def coeffs (K j v N Q r Y L M h h' X y : ℝ) (neg : Bool) :=
  vec (y/Q) ((K*j-K*v)/r/Q) (K*j/N) (r*Q/N)
      (M*h/Q/L) (M*h'/Q/L) (h*X/Q/(K*j)/L) (h'*X/Q/(K*v)/L)
      (y*Y/(K*(j*v))/L) (Y/(r*v)/L) neg

theorem formula {K j v N Q r Y L M h h' X y : ℝ} (neg : Bool) (z : Plane)
    (hk : 0 < K) (hj : 0 < j) (hv : 0 < v) (hq : 0 < Q) (hy : 0 < Y) (hl : 0 < L) :
    let c := K*(j*v)
    let s := z+move c Y
    let b := exp (z 0)/v
    let b' := exp (z 0)/j
    (pad s:ℂ) * (orient neg (
      (one.bump ((b+r*y)/N):ℂ) *
      wave (M*h/Q) (M*h'/Q) (h*X/Q/b) (h'*X/Q/b') (y/Q) ((y+(b-b')/r)/Q)) *
      (char25 (-(y*(exp (z 1)/exp (z 0)))) * char25 (-exp (z 1)/(r*v)))) =
      fixed.eval L (coeffs K j v N Q r Y L M h h' X y neg,s) := by
  intro c s b b'
  have hc : 0 < c := by unfold c; positivity
  have hs : exp (s 0) = exp (z 0)/c := by simp [s,move,pt,exp_add,exp_neg,exp_log hc,div_eq_mul_inv]
  have ht : exp (s 1) = exp (z 1)/Y := by simp [s,move,pt,exp_add,exp_neg,exp_log hy,div_eq_mul_inv]
  have hb : b = K*j*exp (s 0) := by rw [hs]; unfold b c; field_simp
  have hb' : b' = K*v*exp (s 0) := by rw [hs]; unfold b' c; field_simp
  have lm (x : ℝ) : L*(x/L) = x := by field_simp
  unfold coeffs
  rw [← combine_sign]
  dsimp only
  have ee : -(y*(exp (z 1)/exp (z 0))) = -(L*(y*Y/(K*(j*v))/L)*exp (s 1)/exp (s 0)) := by
    rw [hs,ht]; unfold c; field_simp
  have ef : -exp (z 1)/(r*v) = -(L*(Y/(r*v)/L)*exp (s 1)) := by
    rw [ht,lm]; rw [show Y/(r*v)*(exp (z 1)/Y) = exp (z 1)/(r*v) by field_simp]; ring
  rw [ee,ef,hb,hb',lm,lm,
    lm,lm,
    show r*Q/N*(y/Q) = r*y/N by field_simp]
  simp only [lm]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring_nf
end MX49
