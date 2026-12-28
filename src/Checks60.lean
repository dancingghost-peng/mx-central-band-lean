import Height60
import Physical60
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

namespace Scene
variable (s : Scene) {H : ℕ} {Q K f z : ℝ}

/-- Uniform arithmetic checks on the original window. No norm of any sum. -/
structure Check (H : ℕ) (Q K f z : ℝ) : Prop where
  hh : 0 < H
  hp : 0 < Q
  hk : 0 < K
  big : 2 ≤ T H
  X : (s.X:ℝ) ≤ 2*H
  top : (s.Q.n:ℝ) ≤ (H:ℝ)^2
  q : (s.Q.n:ℝ) ≤ T H*Q
  k : (s.K.n:ℝ) ≤ Q
  kmax : 5*(s.K.n:ℝ) ≤ (H:ℝ)^4
  mult : 4*(s.K.n:ℝ) ≤ T H*K
  short : ∀ j ∈ s.S, (H:ℝ)^z ≤ j ∧ (j:ℝ) ≤ 2*(H:ℝ)^z
  y : (s.Q.n:ℝ) ≤ s.K.n*(H:ℝ)^z
  geom : (s.K.n:ℝ)*(2*(H:ℝ)^z)/s.N.n ≤ 12
  step : ∀ c ∈ s.C, (s.R:ℝ)*c*s.Q.n/s.N.n ≤ 64
  hu : 1 ≤ s.U
  u : 3*(s.U:ℝ) ≤ T H*(H:ℝ)^f
  sq : (s.U:ℝ)^2 ≤ T H*(H:ℝ)^z
  pulse : (s.M.n:ℝ)*s.U/s.Q.n ≤ speed H
  phase : (s.U:ℝ)*s.X/s.Q.n/(s.K.n*(H:ℝ)^z) ≤ speed H
  drift : 5*(H:ℝ)^(2/1000000000:ℝ)+1 ≤ window H
  prod : ∀ c ∈ s.C, 4*(s.K.n:ℝ)*(H:ℝ)^z*s.Q.n*c ≤ (T H)^3*H*s.U
  aux : ∀ c ∈ s.C, 4*(c:ℝ) ≤ T H
  thin : ∀ c ∈ s.C, 1+4*(c:ℝ)*s.U/(H:ℝ)^z ≤ T H
  period : ∀ i : s.I, 5*(s.selected i).C/(s.selected i).Y ≤ (H:ℝ)^5
  bottom : ∀ i : s.I, 4*(s.selected i).C^2*(s.selected i).B ≤ (H:ℝ)^16
  topSpec : ∀ i : s.I, let v := s.selected i
    80*π*Real.sqrt ((v.A:ℝ)*v.topD*window H/(v.C*v.B*v.Y)) ≤ slack eps H

theorem physical (a : s.Check H Q K f z) (i : s.I) : Physical H (s.selected i) := by
  let v := s.selected i
  have hh := a.hh
  have he := s.live_props i
  obtain ⟨h₁,h₂,hc,hr⟩ := s.pool_size i
  have hx : (v.A:ℝ)*v.V=s.X := by exact_mod_cast s.commonX i.val
  have hm : (s.Q.n:ℝ) ≤ v.C :=
    a.y.trans ((mul_le_mul_of_nonneg_left (a.short _ h₁).1
      (Nat.cast_nonneg (α:=ℝ) s.K.n)).trans v.prefix_le)
  refine ⟨hh,?_,v.y_le.trans a.top,a.period i,v.width_control
    (by exact_mod_cast hh) (v.y_le.trans hm) a.drift⟩
  apply v.jets (one_le_rpow (by exact_mod_cast hh : 1 ≤ (H:ℝ)) (by norm_num)) he.2.1 he.2.2
  · change (s.K.n:ℝ)*v.J₁/s.N.n ≤ _
    apply le_trans _ a.geom
    gcongr
    exact (a.short _ h₁).2
  · change |(v.r:ℝ)*v.c*s.Q.n/s.N.n| ≤ _
    simp only [abs_div,abs_mul,Nat.abs_cast,←Int.cast_abs]
    apply le_trans _ (a.step _ hc)
    gcongr
    exact_mod_cast (show |v.r| ≤ (s.R:ℤ) by rw [←Int.natCast_natAbs];exact_mod_cast (show v.r.natAbs ≤ s.R from hr))
  · exact a.pulse
  · intro j hj
    have hj' : j ∈ s.S := by simp only [mem_insert,mem_singleton] at hj;rcases hj with rfl|rfl <;> assumption
    change (s.U:ℝ)*(v.A*v.V:ℝ)/s.Q.n/(s.K.n*j) ≤ _
    rw [hx]
    apply le_trans _ a.phase
    have hK := s.K.pos
    gcongr
    exact (a.short _ hj').1
end Scene

end MX60
