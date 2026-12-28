import Poisson59
open Finset Filter
noncomputable section
namespace MX59
open MX MX18 MX19 MX19.Estimate MX19.Estimate.Spec MX58
open scoped FourierTransform ContDiff Classical SchwartzMap
open Real MeasureTheory FourierTransform
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 18000

variable {r V B I t z n b q a X c k P u : ℤ}

/-- Work at the original period. There is no division by gcd(A,c). -/
theorem one_aux (h : ℤ) (hq : q ≠ 0) (hb : b ≠ 0) (hr : IsCoprime r b)
    (hn : n = b+r*c*q) (ha : q ∣ n*a-X*V)
    (hz : b ∣ n*z-r*V*B) (hi : b ∣ B*I-1) (hu : IsCoprime n b) :
    ∃ m : ℤ, (h:ℝ)*a/q = (h:ℝ)*X*V/(q*b)-(h:ℝ)*X*c*I*z/b+m := by
  have hc : IsCoprime q b := by
    obtain ⟨d,e,h⟩ := hu
    exact ⟨d*r*c,d+e,by linear_combination h - d*hn⟩
  have hg : b ∣ c*q*I*z-V := by
    apply hr.symm.dvd_of_dvd_mul_left
    obtain ⟨s,hs⟩ := hz
    obtain ⟨l,hl⟩ := hi
    exact ⟨I*(s-z)+r*V*l,by linear_combination I*hs + r*V*hl - I*z*hn⟩
  have hd : q*b ∣ b*a-X*V+q*X*c*I*z := by
    apply hc.mul_dvd
    · obtain ⟨m,hm⟩ := ha
      exact ⟨m-r*c*a+X*c*I*z,by linear_combination hm - a*hn⟩
    obtain ⟨m,hm⟩ := hg
    exact ⟨a+X*m,by linear_combination X*hm⟩
  obtain ⟨m,hm⟩ := hd
  have hq' : (q:ℝ) ≠ 0 := by exact_mod_cast hq
  have hb' : (b:ℝ) ≠ 0 := by exact_mod_cast hb
  have he : (b:ℝ)*a-X*V+q*X*c*I*z = (q:ℝ)*b*m := by exact_mod_cast hm
  refine ⟨h*m,?_⟩
  push_cast
  field_simp
  linear_combination (h:ℝ)*he

theorem unit_reduce (a : ℤ) (hn : n = k*a+r*V*B*t)
    (hu : P ∣ r*V*B*u-a) (hz : k*P ∣ (t+k*u)*z-1) :
    k*P ∣ n*z-r*V*B := by
  obtain ⟨i,hi⟩ := hu
  obtain ⟨m,hm⟩ := hz
  exact ⟨r*V*B*m-i*z,by linear_combination r*V*B*hm-k*z*hi+z*hn⟩

theorem unit_iff (a : ℤ) (hn : n = k*a+r*V*B*t) (hr : IsCoprime (r*V*B) (k*P))
    (hu : P ∣ r*V*B*u-a) :
    IsCoprime n (k*P) ↔ IsCoprime (t+k*u) (k*P) := by
  obtain ⟨i,hi⟩ := hu
  have he : r*V*B*(t+k*u) = n+k*P*i := by linear_combination k*hi-hn
  rw [← show IsCoprime (r*V*B*(t+k*u)) (k*P) ↔ IsCoprime (t+k*u) (k*P)
    from ⟨fun h => h.of_isCoprime_of_dvd_left (dvd_mul_left _ _),hr.mul_left⟩,he]
  constructor
  · rintro ⟨d,e,h⟩
    exact ⟨d,e-d*i,by linear_combination h⟩
  · rintro ⟨d,e,h⟩
    exact ⟨d,e+d*i,by linear_combination h⟩

end MX59
