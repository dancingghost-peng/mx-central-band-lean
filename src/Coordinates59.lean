import Actual59
open Finset Filter
noncomputable section
namespace MX59
open MX MX18 MX19 MX19.Estimate MX19.Estimate.Spec MX58
open scoped FourierTransform ContDiff Classical SchwartzMap
open Real MeasureTheory FourierTransform
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 18000

open MX49
theorem compatible {r T k n j l c e : ℤ} (h : IsCoprime k (r*T))
    (hd : c ∣ T) (hf : e ∣ T)
    (h₁ : r*c ∣ n-k*j) (h₂ : r*e ∣ n-k*l) :
    ∃ b : ℤ, c ∣ b ∧ r*e ∣ j+r*b-l := by
  obtain ⟨a,u,hu⟩ := h
  obtain ⟨x,hx⟩ := h₁
  obtain ⟨y,hy⟩ := h₂
  have hv : a*n-j = r*(a*c*x-u*T*j) := by linear_combination a*hx+j*hu
  have hw : a*n-l = r*(a*e*y-u*T*l) := by linear_combination a*hy+l*hu
  refine ⟨a*c*x-u*T*j,dvd_sub (dvd_mul_of_dvd_left (dvd_mul_left ..) _)
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd _) _),?_⟩
  obtain ⟨v,hv'⟩ := hf
  exact ⟨a*y-u*v*l,by linear_combination hw-hv-r*u*l*hv'⟩

theorem affine {n j l k r V B c e Q q q' t b : ℝ}
    (hc : 0 < c) (he : 0 < e) (hq : 0 < Q) (hr : r ≠ 0) (hv : 0 < V) (hb : 0 < B)
    (ht : n=k*(j+r*b)+r*V*B*t) (hn : n=k*j+r*c*q) (hm : n=k*l+r*e*q') :
    q/Q=(t+k*(b/(V*B)))/(Q*c/(V*B)) ∧
    q'/Q=c/e*(q/Q)+k*(j-l)/(r*e*Q) := by
  constructor
  · apply mul_left_cancel₀ hr
    field_simp
    apply mul_left_cancel₀ hr
    linear_combination ht-hn
  · field_simp
    linear_combination hn-hm

def axes (K J J' N Q R C C' M h h' X : ℝ) : Ax :=
  ⟨K*J/N,R*C*Q/N,K*(J-J')/(R*C'*Q),C/C',M*h/Q,M*h'/Q,
    h*X/Q/(K*J),h'*X/Q/(K*J')⟩

theorem axes_value {K J J' N R C C' X k n y q q' : ℝ} (Q M : MX48.Scale)
    (i i' : ℤ) (hQ : 4 ≤ Q.n) (hk : 0 < K)
    (hy : y=k/K) (hn : n=k*J+R*C*q)
    (he : q'/Q.n=C/C'*(q/Q.n)+k*(J-J')/(R*C'*Q.n)) :
    (axes K J J' N Q.n R C C' M.n i i' X).weight y (q/Q.n) =
     (one.bump (n/N):ℂ) * ((((Q.n:ℝ)/M.n)^2:ℝ) *
      (fQ Q M i q * star (fQ Q M i' q')) *
      char25 ((i:ℝ)*X*MX48.recip q/(k*J)-(i':ℝ)*X*MX48.recip q'/(k*J'))) := by
  have h := Q.pos
  rw [combine _ _ hQ,Ax.weight,hy,hn]
  dsimp only [axes]
  have ht : K * J / N * (k/K)+R*C*Q.n/N*(q/Q.n)=(k*J+R*C*q)/N := by
    simp only [div_eq_mul_inv]
    field_simp
  have hd : K*(J-J')/(R*C'*Q.n)*(k/K)=k*(J-J')/(R*C'*Q.n) := by
    field_simp
  have hs (i j : ℝ) : i*X/Q.n/(K*j)/(k/K) = i*X/Q.n/(k*j) := by
    simp only [div_eq_mul_inv,mul_inv,inv_inv]
    field_simp
  rw [ht,hd,←he,hs,hs]

end MX59
