import Total91
import Variance91
open MeasureTheory Filter Set Real
open scoped Topology UpperHalfPlane ENNReal ContDiff MatrixGroups ComplexInnerProductSpace Classical
noncomputable section
namespace MX91
open MX MX18 MX19 MX19.Estimate MX19.Estimate.Spec CongruenceSubgroup
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
variable {n : ℕ} {sf : Squarefree n}


variable {f : ℍ → ℝ} {l : ℝ}

theorem all_level (sf : Squarefree n) {P : ℍ → Prop} (h : ∀ᵐ z ∂area43 n, P z) :
    ∃ z, P z := by
  let _ := count33
  let _ := open36
  have t := (ae_restrict_iff' (actual33 sf).meas).mp h
  have u : ∀ᵐ z : ℍ, ∀ r : G33, r • z ∈ region33 n → P (r • z) :=
    ae_all_iff.mpr fun r => (mp33 r).quasiMeasurePreserving.ae t
  obtain ⟨z,hv,hz⟩ := (u.and (actual33 sf).cover).exists
  obtain ⟨r,_,hr⟩ := hz
  exact ⟨_,hv r hr⟩

theorem rigid (sf : Squarefree n) (c : Continuous f)
    (i : Integrable (fun z => (f z)^2) (area43 n))
    (a : ∀ (g : eff33 n) z, f (g • z) = f z)
    (p : ∀ z, Sol37 l (2*π*f z) (B37 f z)) (b : l≤0) :
    ∃ v : ℝ, ∀ z, f z = v := by
  have h (s : ℝ) (e : 0<s) :
      ∀ᵐ z ∂area43 n, ∀ w ∈ ball37 z s, f w = f z := by
    obtain ⟨q,t⟩ := total sf (f:=fun z => (f z)^2) (c.pow 2) i
      (fun g z => congrArg (fun v : ℝ => v^2) (a g z)) e
    have j := i.const_mul (2*π*s)
    have y : (∫ z, B37 (fun w => (f w)^2) z s - (2*π*s)*(f z)^2 ∂area43 n) = 0 := by
      rw [integral_sub q j]
      exact sub_eq_zero.mpr t
    have v := (integral_eq_zero_iff_of_nonneg (fun z => sub_nonneg.mpr
      ((split_bound c e b (p z)).1.trans (split_bound c e b (p z)).2)) (q.sub j)).mp y
    filter_upwards [v] with z hz
    exact equality c e b (p z) (sub_eq_zero.mp hz)
  obtain ⟨z,hz⟩ := all_level sf (ae_all_iff.mpr (fun j : ℕ => h ((j:ℝ)+1) (by positivity)))
  refine ⟨f z,fun w => ?_⟩
  obtain ⟨j,hj⟩ := exists_nat_gt (u37 z w)
  exact hz j w (show u37 z w < (j:ℝ)+1 by linarith)

theorem liouville (sf : Squarefree n) (v : ℍ → ℂ) (l : ℝ) (a : Autom33 n false 0 v)
    (i : MemLp v 2 (area43 n)) (c : Continuous v) (p : Eigen37 l v) (b : l≤0) :
    ∃ u : ℂ, ∀ z, v z = u := by
  have j : Integrable (fun z => ‖v z‖^2) (area43 n) :=
    i.integrable_norm_pow (by decide)
  have scalar (P : ℂ → ℝ) (q : Continuous P) (d : ∀ x, |P x| ≤ ‖x‖)
      (h : PDE37 l (coord37 v P)) : ∃ u : ℝ, ∀ z, P (v z) = u := by
    apply rigid sf (f:=fun z => P (v z)) (q.comp c) _ _ _ b
    · apply j.mono' ((q.comp c).pow 2).aestronglyMeasurable
      filter_upwards with z
      change ‖(P (v z))^2‖ ≤ _
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact sq_le_sq.mpr ((d _).trans (le_abs_self _))
    · intro g z
      rw [(stable36 a).eff]
    · intro z
      have u := h.ball z
      rw [show onH37 (coord37 v P) = fun x => P (v x) from funext (coord37val _ _)] at u
      exact u
  obtain ⟨x,hx⟩ := scalar _ Complex.continuous_re Complex.abs_re_le_norm p.1
  obtain ⟨y,hy⟩ := scalar _ Complex.continuous_im Complex.abs_im_le_norm p.2
  exact ⟨⟨x,y⟩,fun z => Complex.ext (hx z) (hy z)⟩
end MX91
