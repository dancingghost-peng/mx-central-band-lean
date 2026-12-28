import Level38
open MeasureTheory Filter Set Real
open scoped Topology UpperHalfPlane ENNReal ContDiff
noncomputable section
namespace MX19
namespace Estimate
namespace Spec
set_option autoImplicit false
set_option maxHeartbeats 900000

open scoped MatrixGroups Modular Pointwise ComplexInnerProductSpace
open CongruenceSubgroup ModularGroup
open scoped Classical
variable {n d k : ℕ} {h : Bool} {f g : ℍ → ℂ}

variable {a y : ℝ}

theorem lineScale38 (ha : 0 < a) (hy : 0 < y) (b : ℝ) (f : ℍ → ℂ) :
    line38 (f ∘ affine38 ha b) hy = fun x => line38 f (mul_pos ha hy) (a*x+b) := by
  funext x
  rw [line38,line38,Function.comp_apply,affinePoint38]

theorem affineInv38 (ha : 0 < a) (b : ℝ) :
    affine38 ha b ∘ affine38 (inv_pos.mpr ha) (-a⁻¹*b) = id := by
  funext z
  apply UpperHalfPlane.ext
  change (a:ℂ)*(((a⁻¹:ℝ):ℂ)*z+((-a⁻¹*b:ℝ):ℂ))+b = z
  push_cast
  have e : (a:ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  field_simp
  ring

theorem tail38.affine (v : tail38 f) (ha : 0 < a) (b : ℝ) :
    tail38 (f ∘ affine38 ha b) := by
  obtain ⟨C,T,r⟩ := v
  refine ⟨C/a,T/a,fun z hz => ?_⟩
  rw [le_div_iff₀ ha,mul_assoc,mul_comm z.im a,← affineIm38 ha b]
  apply r
  rw [affineIm38,mul_comm]
  exact (div_le_iff₀ ha).mp hz

structure Width38 (f : ℍ → ℂ) : Prop where
  tail : tail38 f
  period : ∀ {y : ℝ} (hy : 0 < y), Function.Periodic (line38 f hy) 1
  zero : ∀ {y : ℝ} (hy : 0 < y), (∫ x in (0:ℝ)..1, line38 f hy x) = 0

theorem Width38.back (c : Continuous f) (ha : 0 < a) (b : ℝ)
    (v : Width38 (f ∘ affine38 ha b)) :
    tail38 f ∧ ∀ {y : ℝ} (hy : 0 < y), primitiveBound38 (line38 f hy) := by
  have p (t : ℝ) (ht : 0 < t) : primitiveBound38 (line38 (f ∘ affine38 ha b) ht) :=
    boundMode38 (lineCont38 (c.comp (affineCont38 ha b)) ht)
      (v.period ht) one_ne_zero 0 (by rw [zero_add];exact v.zero _)
  have w := v.tail.affine (inv_pos.mpr ha) (-a⁻¹*b)
  rw [Function.comp_assoc,affineInv38,Function.comp_id] at w
  refine ⟨w,?_⟩
  intro y hy
  have j := lineAffine38 (f:=f ∘ affine38 ha b) (inv_pos.mpr ha) (-a⁻¹*b) hy (fun {s} => p s)
  rwa [Function.comp_assoc,affineInv38,Function.comp_id] at j

theorem width38 (sf : Squarefree n) (u : AtCusps38 n h k f) (g : G33) :
    Width38 (Slash33 h k g f ∘ affine38
      (show 0 < (n:ℝ) by exact_mod_cast Nat.pos_of_ne_zero sf.ne_zero) 0) := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero sf.ne_zero
  have p {y : ℝ} (hy : 0 < y) :
      Function.Periodic (line38 (Slash33 h k g f ∘ affine38 hn 0) hy) 1 := by
    rw [lineScale38]
    intro x
    simp only [mul_add,mul_one,add_zero]
    exact atCusp38 u.auto g (mul_pos hn hy) _
  refine ⟨(u.tail g).affine hn 0,p,?_⟩
  intro y hy
  have c := (chart38 (u.mem sf) g).affine hn 0
  simpa only [zero_add] using noMode38 (lineCont38 c.cont hy) (p hy) (c.osc hy) 0

end Spec
end Estimate
end MX19
