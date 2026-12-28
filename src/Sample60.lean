import Root60
open Finset Filter
noncomputable section
namespace MX60
open MX59 MX49
open MX MX18 MX19 MX19.Estimate MX19.Estimate.Spec MX58
open scoped FourierTransform ContDiff Classical SchwartzMap
open Real MeasureTheory FourierTransform
set_option autoImplicit false
set_option maxHeartbeats 5400000
set_option maxRecDepth 18000

namespace Lane
variable (s : Lane) {k : ℕ}

def raw (x : MX59.Pair) (hk : 0 < k) (t : ℤ) :=
  if hn : IsCoprime (s.n k t) ((k*s.P:ℕ):ℤ) then
    let u := s.leftSide hk hn x
    let v := s.rightSide hk hn x
    let w := (one.bump ((s.n k t:ℝ)/s.N.n):ℂ) * ((((s.Q.n:ℝ)/s.M.n)^2:ℝ) *
      (fQ s.Q s.M u.h u.q * star (fQ s.Q s.M v.h v.q)))
    w*(𝐞 (u.angle-v.angle):ℂ)
  else 0

theorem sample (x : MX59.Pair) (hk : 0 < k) (t : ℤ)
    (hn : IsCoprime (s.n k t) ((k*s.P:ℕ):ℤ)) :
    record s.r s.V s.A (s.n k t) (k*s.P) (s.D x) (s.raw x hk t)
      (((s.p x).test ((k*s.P:ℕ)/s.C)).f ((t+k*s.σ)/s.Y)) := by
  let u := s.leftSide hk hn x
  let v := s.rightSide hk hn x
  have hq : (u.q:ℝ)/s.Q.n = (t+k*s.σ)/s.Y := by
    have h : (s.n k t:ℝ) = k*((s.J₁:ℝ)+s.r*s.b)+s.r*s.V*s.B*t := by
      unfold n position origin;push_cast;rfl
    have e : (s.n k t:ℝ) = k*s.J₁+s.r*s.c*u.q := by
      exact_mod_cast (show s.n k t=(k:ℤ)*s.J₁+s.r*s.c*u.q from u.row)
    unfold σ Y
    have ha := s.Q.pos
    have hb := s.hb
    have hc := s.hc
    have hd := s.hV
    have hr := s.hr
    field_simp
    apply mul_left_cancel₀ (show (s.r:ℝ) ≠ 0 by exact_mod_cast hr)
    linear_combination h-e
  have hd : u.num-v.num = s.D x := by
    change (s.c:ℤ)*s.h x.1*s.v-(s.e:ℤ)*s.h x.2*s.j = _
    unfold D a;push_cast;ring
  have he : ((k*s.P:ℕ):ℝ)/s.C=(k:ℝ)/s.K.n := by
    rw [C,Nat.cast_mul,mul_div_mul_right _ _ (by exact_mod_cast s.hp.ne' : (s.P:ℝ) ≠ 0)]
  rw [he,←hq,raw,dif_pos hn,←hd]
  apply real_record u v s.Q s.M s.K.n s.N.n s.J₁ s.J₂ k
    (by exact_mod_cast s.K.pos) s.hQ _ _ (by exact_mod_cast s.he : 0 < (s.e:ℝ)) s.hr
  · change (((k:ℤ)*_:ℤ):ℝ) = _;push_cast;rfl
  · change (((k:ℤ)*_:ℤ):ℝ) = _;push_cast;rfl
end Lane

end MX60
