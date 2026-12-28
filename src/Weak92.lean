import Probe92
import Descent92
import Detect92
open MeasureTheory Filter Set Real
open scoped Topology UpperHalfPlane ENNReal ContDiff MatrixGroups ComplexInnerProductSpace Classical
noncomputable section
namespace MX92
open MX91
open MX MX18 MX19 MX19.Estimate MX19.Estimate.Spec CongruenceSubgroup
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
variable {n : ℕ} {sf : Squarefree n}


structure Component (n : ℕ) (P : ℂ → ℝ) : Prop where
  c : Continuous P
  bound : ∀ x, |P x|≤‖x‖
  mult : ∀ (r : ℝ) (z : ℂ), P ((r:ℂ)*z) = r*P z
  integral : ∀ a : ℍ → ℂ, Integrable a (area43 n) →
    P (∫ z, a z ∂area43 n) = ∫ z, P (a z) ∂area43 n

variable {P : ℂ → ℝ} {f : ℂ → ℝ} {a : ℍ → ℝ}
theorem re (n : ℕ) : Component n Complex.re :=
  ⟨Complex.continuous_re,Complex.abs_re_le_norm,by simp,fun _ i => (integral_re i).symm⟩
theorem im (n : ℕ) : Component n Complex.im :=
  ⟨Complex.continuous_im,Complex.abs_im_le_norm,by simp,fun _ i => (integral_im i).symm⟩

theorem component (sf : Squarefree n) (h : Component n P) (x : H n) :
    ∃ a, Lifted n a ∧ (fun z => P (x z)) =ᵐ[area43 n] a := by
  let := finite sf
  have m := h.c.measurable.comp (Lp.stronglyMeasurable x).measurable
  apply lift_real sf _ m
  apply ((Lp.memLp x).integrable (by norm_num : 1≤(2:ℝ≥0∞))).norm.mono' m.aestronglyMeasurable
  exact Eventually.of_forall fun _ => h.bound _

theorem read (sf : Squarefree n) (h : Component n P) (x y : H n)
    (b : (fun z => P (x z)) =ᵐ[area43 n] a)
    (_d : Reg n f) (v : (y : ℍ → ℂ) =ᵐ[area43 n] complex f) :
    P ⟪y,x⟫ = ∫ z in region33 n, f z*a z := by
  rw [L2.inner_def]
  change P (∫ z, x z * star (y z) ∂area43 n) = _
  rw [h.integral (fun z => x z * star (y z)) ((Lp.memLp x).integrable_mul (Lp.memLp y).star)]
  apply integral_congr_ae
  filter_upwards [b,v] with z h₁ h₂
  change P (x z * star (y z)) = f z*a z
  rw [h₂,complex,mul_comm,Complex.star_def,Complex.conj_ofReal,h.mult,←h₁]

def PlaneWeak (a : ℍ → ℝ) (l : ℝ) := ∀ f, Sm f → Compact f →
  (∫ z : ℍ, laplace37 f z * a z) = l * ∫ z : ℍ, f z*a z

theorem descend (sf : Squarefree n) (h : Component n P) (x : H n)
    (b : (fun z => P (x z)) =ᵐ[area43 n] a) (v : Lifted n a) {l : ℝ} (t : Weak x l) :
    PlaneWeak a l := by
  intro f c k
  have j := projected n c k
  let p := probe sf j
  have e : (p.delta : ℍ → ℂ) =ᵐ[area43 n] complex (laplace37 (project n f)) := by
    rw [←lap_c];exact p.lap2.coeFn_toLp
  have u := congrArg P (t p)
  rw [read sf h _ _ b j.lp e,h.mult,read sf h x p.value b j p.val2.coeFn_toLp] at u
  erw [unfold_pair sf v c.lp.cont (compact_lp k),unfold_pair sf v c.cont k,←lp_project n c k]
  simpa only [project,wrap_val,onH37] using u

theorem vanish (sf : Squarefree n) (h : Component n P) (x : H n)
    (w : ∀ p : Probe n, ⟪p.value,x⟫ = 0) : ∀ᵐ z ∂area43 n, P (x z) = P 0 := by
  obtain ⟨a,v,b⟩ := component sf h x
  have y : P 0 = 0 := by simpa using h.mult 0 0
  have i := detect v.localInt (by
    intro f c k
    have j := projected n c k
    let p := probe sf j
    have e := read sf h x p.value b j p.val2.coeFn_toLp
    rw [w,y] at e
    erw [unfold_pair sf v c.cont k]
    simpa only [project,wrap_val] using e.symm)
  filter_upwards [b,ae_restrict_of_ae i] with z hz hw
  exact hz.trans (hw.trans y.symm)

theorem separates (sf : Squarefree n) (x : H n)
    (w : ∀ p : Probe n, ⟪p.value,x⟫ = 0) : x=0 := by
  apply Lp.ext
  refine EventuallyEq.trans ?_ (Lp.coeFn_zero _ _ _).symm
  filter_upwards [vanish sf (re n) x w,vanish sf (im n) x w] with z u v
  exact Complex.ext u v
end MX92
