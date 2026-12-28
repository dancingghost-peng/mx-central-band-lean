import Classics43
open MeasureTheory Filter Real
open scoped Topology UpperHalfPlane ENNReal ContDiff Classical
noncomputable section
namespace MX90
open Finset MX MX18 MX19 MX19.Estimate MX19.Estimate.Spec
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 10000
attribute [local irreducible] code32 origin32 key32
variable {N i j x y k : ℕ} {h : Bool} {s r : Seeds32} {U : ℝ} {sg : ℤ}

abbrev Sq := Set.Icc (0:ℝ) 1 × Set.Icc (0:ℝ) 1
structure Chart where
  μ : Measure Sq
  fin : IsFiniteMeasure μ
  X : Sq → ℝ
  Y : Sq → ℝ
  cx : Continuous X
  cy : Continuous Y
  pos : ∀ w, 0 < Y w

attribute [instance] Chart.fin

def average (K : Chart) (f : ℍ → ℂ) (z : ℍ) :=
  ∫ w, f (point38 (z.re + z.im*K.X w) (mul_pos z.im_pos (K.pos w))) ∂K.μ

theorem no_constant (K : Chart) (f : sections43 N false 0) (b : G33)
    {y : ℝ} (hy : 0 < y) :
    (∫ x in (0:ℝ)..(N:ℝ), line38 (average K (Slash33 false 0 b f.val)) hy x) = 0 := by
  let g := Slash33 false 0 b f.val
  let v (x : ℝ) (w : Sq) := line38 g (mul_pos hy (K.pos w)) (x+y*K.X w)
  have c : Continuous (Function.uncurry v) := by
    apply ((chart38 f.property.1 b).cont).comp (f:=fun z : ℝ × Sq =>
      point38 (z.1+y*K.X z.2) (mul_pos hy (K.pos z.2)))
    apply continuous_induced_rng.mpr
    change Continuous (fun z : ℝ × Sq => (⟨z.1+y*K.X z.2,y*K.Y z.2⟩ : ℂ))
    rw [show (fun z : ℝ × Sq => (⟨z.1+y*K.X z.2,y*K.Y z.2⟩ : ℂ)) =
      (fun z => (↑(z.1+y*K.X z.2):ℂ) + ↑(y*K.Y z.2)*Complex.I) by
        funext z;apply Complex.ext <;> simp]
    have cx := K.cx
    have cy := K.cy
    fun_prop (disch:=assumption)
  have ok : Integrable (Function.uncurry v)
      ((volume.restrict (Set.uIoc 0 (N:ℝ))).prod K.μ) := by
    have a := c.continuousOn.integrableOn_compact (μ:=volume.prod K.μ)
      ((isCompact_uIcc (a:=(0:ℝ)) (b:=(N:ℝ))).prod (isCompact_univ (X:=Sq)))
    have m := a.mono_set (Set.prod_mono (Set.uIoc_subset_uIcc) (Set.Subset.refl _))
    rw [IntegrableOn,← Measure.prod_restrict,Measure.restrict_univ] at m
    exact m
  change (∫ x in (0:ℝ)..(N:ℝ), ∫ w, v x w ∂K.μ) = 0
  rw [intervalIntegral_integral_swap ok]
  apply integral_eq_zero_of_ae
  refine Eventually.of_forall fun w => ?_
  have e := chartMean38 f.property.1 b (mul_pos hy (K.pos w))
    (atCusp38 f.property.2 b _) (y*K.X w)
  dsimp only [v,Pi.zero_apply]
  rw [intervalIntegral.integral_comp_add_right (line38 g (mul_pos hy (K.pos w))),zero_add,add_comm (N:ℝ)]
  exact e

theorem keeps_tail (K : Chart) {f : ℍ → ℂ} (d : Fall38 f) : tail38 (average K f) := by
  obtain ⟨C,w⟩ := d
  have ok : Continuous (fun u => C / K.Y u) :=
    continuous_const.div K.cy fun v => (K.pos v).ne'
  refine ⟨∫ u, C / K.Y u ∂K.μ,1,fun z _ => ?_⟩
  rw [←le_div_iff₀ z.im_pos,←integral_div]
  apply norm_integral_le_of_norm_le
  · exact (ok.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).div_const _
  refine Eventually.of_forall fun u => ?_
  rw [le_div_iff₀ z.im_pos,le_div_iff₀ (K.pos u),mul_assoc]
  exact w (point38 (z.re+z.im*K.X u) (mul_pos z.im_pos (K.pos u)))

/-- General truncated resolvent representation, imposed only on bounded
continuous automorphic functions. No cuspidality is requested of the images. -/
def Green {sf : Squarefree N} (A : Ambient43 sf) : Prop :=
  ∀ f : ℍ → ℂ, Autom33 N false 0 f → Continuous f → (∃ C, ∀ z, ‖f z‖ ≤ C) →
  ∀ x : L43 N, (x : ℍ → ℂ) =ᵐ[area43 N] f →
  ∃ u : ℕ → L43 N, Tendsto u atTop (𝓝 (resolvent43 A.J x)) ∧
    ∀ j, ∃ (g : ℍ → ℂ) (K : Chart), Continuous g ∧ Autom33 N false 0 g ∧
      ((u j : L43 N) : ℍ → ℂ) =ᵐ[area43 N] g ∧
      ∀ b : G33, Slash33 false 0 b g = average K (Slash33 false 0 b f)

theorem stable {sf : Squarefree N} {A : Ambient43 sf} (p : Green A) : A.Stable := by
  intro f
  have fb := bounded38 sf f.property.2 (fun a => (chart38 f.property.1 a).fall)
  obtain ⟨u,l,w⟩ := p f.val f.property.2 (reg38.cont _ f.property.1) fb (embed43 sf false 0 f)
    (square43 sf f).coeFn_toLp
  apply (cuspClosed43 sf).mem_of_tendsto l
  refine Eventually.of_forall fun j => ?_
  obtain ⟨g,K,c,a,e,hg⟩ := w j
  have t : AtCusps38 N false 0 g := by
    refine ⟨a,c,fun b => ?_,fun b _ hy => ?_,by simp,by simp⟩
    · rw [hg];exact keeps_tail K (chart38 f.property.1 b).fall
    rw [hg];exact no_constant K f b hy
  let v : sections43 N false 0 := ⟨g,t.mem sf,a⟩
  have ez : embed43 sf false 0 v = u j := Lp.ext ((square43 sf v).coeFn_toLp.trans e.symm)
  exact (LinearMap.range (embed43 sf false 0)).le_topologicalClosure ⟨v,ez⟩
end MX90
