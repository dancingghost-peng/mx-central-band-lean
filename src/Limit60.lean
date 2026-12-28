import Height60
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
theorem center_identity (v : Lane) (W : ℝ) :
    (v.A:ℝ)*v.topD*W/(v.C*v.B*v.Y) =
    (v.U:ℝ)*(v.A*v.V:ℝ)/v.Q.n/(v.K.n*v.J₁:ℝ)*W +
    ((v.U:ℝ)*(v.A*v.V:ℝ)/v.Q.n/(v.K.n*v.J₂:ℝ))*((v.e:ℝ)/v.c)*W := by
  have hj := v.hj
  have hv := v.hv
  have hg := v.hg
  have hk := v.K.pos
  have hc := v.hc
  have hq := v.Q.pos
  have hb := v.hb
  have hv' := v.hV
  rw [topD,C,Y,a,v.first,v.j₁,v.j₂]
  push_cast
  field_simp

theorem top_limit (v : Lane) {H : ℕ} {J : ℝ}
    (hj : 0 < J) (hl : J ≤ v.J₁) (hr : J ≤ v.J₂)
    (hc : v.e ≤ 2*v.c)
    (phase : (v.U:ℝ)*(v.A*v.V:ℝ)/v.Q.n/(v.K.n*J) ≤ speed H)
    (room : 80*π*Real.sqrt (3*speed H*window H) ≤ slack eps H) :
    80*π*Real.sqrt ((v.A:ℝ)*v.topD*window H/(v.C*v.B*v.Y)) ≤ slack eps H := by
  rw [v.center_identity]
  have hp := v.K.pos
  have ha := v.hc
  have hw : 0 ≤ window H := by unfold window;positivity
  have hs : 0 ≤ speed H := by unfold speed;positivity
  have he : (v.e:ℝ)/v.c ≤ 2 := (div_le_iff₀ (by positivity)).mpr (by exact_mod_cast hc)
  have h (j : ℕ) (h : J ≤ j) :
      (v.U:ℝ)*(v.A*v.V:ℝ)/v.Q.n/(v.K.n*j:ℝ) ≤ speed H := by
    apply le_trans _ phase
    gcongr
  apply le_trans _ room
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.sqrt_le_sqrt
  apply le_trans (b:=speed H*window H + speed H*2*window H)
  · exact add_le_add (mul_le_mul_of_nonneg_right (h _ hl) hw)
      (mul_le_mul_of_nonneg_right (mul_le_mul (h _ hr) he (by positivity) hs) hw)
  exact le_of_eq (by ring)
end Lane

end MX60
