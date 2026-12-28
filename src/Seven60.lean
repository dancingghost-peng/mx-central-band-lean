import Coarse60
import Volume60
import Pulse60
import Main60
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

open MX48
variable {H i d W R X : ℕ} (f : MX57.Frame H i d)

variable {κ : Key} {C : Finset ℕ}

structure Auxiliary (H i d R X : ℕ) (C : Finset ℕ) : Prop where
  prime : ∀ c ∈ C, c.Prime ∧ c.Coprime X ∧ c < J H i
  same : ∀ c ∈ C, ∀ e ∈ C, e ≤ 2*c
  span : ∀ c ∈ C, 4*(c:ℝ) ≤ T H
  step : ∀ c ∈ C, (R:ℝ)*c*(Qs d).n/(N H i).n ≤ 64

theorem row_checks (h : Large H) (hw : 0 < W) (κ : Key)
    (hx : H ≤ X) (hu : X < 2*H) (a : Auxiliary H i d R X C) (hg : MX57.Good H i) :
    let s := rowSeven f hw κ hx R C a.prime
    s.Basis H → s.Check H (nomQ H) (nomK H (rowF f) (rowZ H i)) (rowF f) (rowZ H i) := by
  intro s o
  have hp : 0 < H := by have := f.big;omega
  have hj : 0 < (H:ℝ)^rowZ H i := by positivity
  have hx' : (X:ℝ) ≤ 2*H := by exact_mod_cast hu.le
  have ha (u : s.I) :
      5*(s.selected u).C/(s.selected u).Y ≤ (H:ℝ)^5 ∧
      4*(s.selected u).C^2*(s.selected u).B ≤ (H:ℝ)^16 := by
    apply envelope _ h.big (b_le s o f.h.le u)
    · have hv : (s.selected u).V ≤ X := Nat.le_of_dvd s.xp (s.valid
        (mem_sigma.mp u.val.property).1).vd
      exact (Nat.cast_le.mpr hv).trans hx'
    obtain ⟨hl,hr,_,_⟩ := s.pool_size u
    exact c_max f rfl (MX49.axis (H:=H) (i:=i) (hw:=hw) (X:=X) (κ:=κ) hl).span.2.2.le
      (MX49.axis (H:=H) (i:=i) (hw:=hw) (X:=X) (κ:=κ) hr).span.2.2.le
  obtain ⟨hb,ht,hq,hk,hm,hy,hw',hs⟩ := base_rates f
  refine ⟨hp,by unfold nomQ;positivity,by unfold nomK;positivity,hb,hx',ht,hq,hk,
    span60 f h.big,hm,fun _ hj => axis_size f hw κ X hj,hy,?_,a.step,
    f.first_info.1,hw',hs,pulse60 f,phase60 f h hg hu,h.drift,fun c hc => prod60 f c
    (a.span c hc),a.span,fun c hc => thin60 f c (a.span c hc),
    fun u => (ha u).1,fun u => (ha u).2,?_⟩
  · change ((K H i).n:ℝ)*(2*(H:ℝ)^rowZ H i)/(N H i).n ≤ 12
    have hn := (N H i).pos
    rw [div_le_iff₀ (by positivity),row_n f]
    nlinarith [mul_pos (show (0:ℝ) < (K H i).n by exact_mod_cast (K H i).pos) hj]
  · intro u
    let v := s.selected u
    obtain ⟨hl,hr,hc,_⟩ := s.pool_size u
    have he : v.e ∈ C := (s.valid (mem_sigma.mp u.val.property).1).he
    have hX : (v.A:ℝ)*v.V=X := by exact_mod_cast (show v.A*v.V=X from s.commonX u.val)
    apply v.top_limit hj (axis_size f hw κ X hl).1 (axis_size f hw κ X hr).1 (a.same _ hc _ he) _ h.budget
    rw [hX]
    exact phase60 f h hg hu

end MX60
