import Basis96
open MeasureTheory Filter Set Real
open scoped Topology UpperHalfPlane ENNReal ContDiff MatrixGroups ComplexInnerProductSpace Classical
noncomputable section
namespace MX96
open MX91 ModularGroup
open scoped Modular Pointwise
open MX MX18 MX19 MX19.Estimate MX19.Estimate.Spec CongruenceSubgroup
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 44000
variable {n N i x y : ℕ} {sf : Squarefree n} {l : ℝ} {f : ℍ → ℂ} {s : Seeds32} {h : Bool} {sg : ℤ}
attribute [local irreducible] code32 origin32 key32
open MX90

variable {H : ℝ → ℂ} {σ ev : ℂ} {G : ℝ → ℂ}
def phys (H : ℝ → ℂ) (x : ℝ) := H (Real.exp x)
def shifted (σ : ℂ) (P : ℝ → ℂ) (x : ℝ) :=
  deriv (deriv P) x + potential σ x * P x

theorem plane (a : Geometric42 H) :
    ContDiff ℝ 2 (phys H) ∧ HasCompactSupport (phys H) := by
  obtain ⟨d,K,c,p,z⟩ := a
  constructor
  · have h : ContDiffOn ℝ 3 (phys H) univ :=
      d.comp Real.contDiff_exp.contDiffOn (fun x _ => Real.exp_pos x)
    exact (contDiffOn_univ.mp h).of_le (by norm_num)
  · apply HasCompactSupport.of_support_subset_isCompact
      (c.image_of_continuousOn (Real.continuousOn_log.mono (fun x hx => (p hx : 0 < x).ne')))
    intro x hx
    refine ⟨Real.exp x,?_,Real.log_exp _⟩
    exact by_contra fun e => hx (z _ (Real.exp_pos x) e)

theorem d2 {P : ℝ → ℂ} (a : ContDiff ℝ 2 P) : ContDiff ℝ 1 (deriv P) :=
  (contDiff_succ_iff_deriv.mp (show ContDiff ℝ (1+1) P from a)).2.2

theorem shifted_good (a : Geometric42 H) (σ : ℂ) :
    Continuous (shifted σ (phys H)) ∧ HasCompactSupport (shifted σ (phys H)) := by
  obtain ⟨b,c⟩ := plane a
  have j : Continuous (potential σ) := by unfold potential;fun_prop
  exact ⟨((d2 b).continuous_deriv le_rfl).add (j.mul b.continuous),
    c.deriv.deriv.add (c.mul_left)⟩

theorem ibp (a : Geometric42 H) (o : Ode σ ev G) :
    MX19.Estimate.pair (shifted σ (phys H)) G = ev * MX19.Estimate.pair (phys H) G := by
  obtain ⟨b,c⟩ := plane a
  have d := d2 b
  have l := d.continuous_deriv le_rfl
  have e : Continuous G := continuous_iff_continuousAt.mpr fun x => (o.first x).continuousAt
  have j : Continuous o.dg := continuous_iff_continuousAt.mpr fun x => (o.second x).continuousAt
  have w : Continuous (potential σ) := by unfold potential;fun_prop
  have u : Continuous o.ddg := by
    rw [show o.ddg = fun x => ev*G x - potential σ x * G x by
      funext x;linear_combination o.eq x]
    fun_prop
  refine Transfer.shift (o:=o) {
    df := deriv (phys H)
    ddf := deriv (deriv (phys H))
    first := fun x => (b.differentiable (by norm_num) x).hasDerivAt
    second := fun x => (d.differentiable one_ne_zero x).hasDerivAt
    next := fun _ => rfl
    i0 := (b.continuous.mul e).integrable_of_hasCompactSupport c.mul_right
    i1 := (d.continuous.mul e).integrable_of_hasCompactSupport c.deriv.mul_right
    i2 := (l.mul e).integrable_of_hasCompactSupport c.deriv.deriv.mul_right
    i3 := (d.continuous.mul j).integrable_of_hasCompactSupport c.deriv.mul_right
    i4 := (b.continuous.mul j).integrable_of_hasCompactSupport c.mul_right
    i5 := (b.continuous.mul u).integrable_of_hasCompactSupport c.mul_right
    ip := ((w.mul b.continuous).mul e).integrable_of_hasCompactSupport c.mul_left.mul_right }

theorem radial_shift (a : Geometric42 H) (r : Radial σ ev G) :
    MX19.Estimate.pair (shifted σ (phys H)) (phys G) = ev * mell42 H G := by
  have u := ibp a (r.log 1)
  have e : coord 1 G = phys G := by ext; simp [coord,phys]
  rw [e] at u
  simpa [mell_exp42, transform, shiftTest,phys,MX19.Estimate.pair] using u
end MX96
