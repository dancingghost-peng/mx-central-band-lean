import End43
open MeasureTheory Filter Set Real
open scoped Topology UpperHalfPlane ENNReal ContDiff
noncomputable section
namespace MX19
namespace Estimate
namespace Spec
set_option autoImplicit false
set_option maxHeartbeats 900000

open scoped MatrixGroups Modular Pointwise ComplexInnerProductSpace
open CongruenceSubgroup ModularGroup Finset
open scoped Classical
variable {n m i j p q k : ℕ} {h : Bool} {F G H : Field31} {f g : ℍ → ℂ}

open Module Module.End
variable {ν : ℝ} {L : ℕ → ℝ}
theorem Source41.nonzero44 (s : Source41 n h k ν F L) : pull33 F ≠ 0 := by
  obtain ⟨t,ht,ne⟩ := s.sample
  intro e
  have zero : (fun x => F x t) = 0 := funext fun x => congrFun e (point38 x ht)
  apply ne
  rw [scaled31,Nat.cast_one,div_one,zero]
  simp [four31]

def raw44 (p : ℕ) [hp : Fact p.Prime] : Module.End ℂ (ℍ → ℂ) where
  toFun f z := f (zoom33 hp.out.ne_zero z) + ∑ b : ZMod p, f (lower33 p b z)
  map_add' f g := by funext z; simp [sum_add_distrib]; ring
  map_smul' a f := by funext z; simp [mul_add,mul_sum]

theorem Source41.raw44eq (s : Source41 n h k ν F L) [hp : Fact p.Prime] (v : ¬ p ∣ n) :
    raw44 p (pull33 F) = (((Real.sqrt p * L p:ℝ):ℂ)) • pull33 F := by
  funext z
  have e := s.good p (hp.out.coprime_iff_not_dvd.mpr v).symm z
  rw [action33,zoomval33 hp.out.ne_zero] at e
  exact e

def traces44 (n k p : ℕ) : Set ℂ := {a | ∃ (F : Field31) (ν : ℝ) (L : ℕ → ℝ),
  Source41 n true k ν F L ∧ arith41 F k p / arith41 F k 1 = a}

theorem finiteTraces44 (base : Valence43) (sf : Squarefree n) (k : ℕ)
    (hp : p.Prime) (v : ¬ p ∣ n) : (traces44 n k p).Finite := by
  let : Fact p.Prime := ⟨hp⟩
  let V := sections43 n true k
  let : FiniteDimensional ℂ V := FiniteDimensional.of_injective _ (jetsInj43 base sf k)
  obtain ⟨r,hr⟩ := V.subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr V.subtype_injective)
  let T : Module.End ℂ V := r.comp ((raw44 p).comp V.subtype)
  let u := fun z : ℂ => (scale41 k p:ℂ) * (z / (Real.sqrt p:ℂ))
  apply (T.finite_hasEigenvalue.image u).subset
  rintro a ⟨F,ν,L,s,rfl⟩
  let f : V := ⟨pull33 F,s.fresh.1⟩
  refine ⟨((Real.sqrt p * L p:ℝ):ℂ),?_,?_⟩
  · apply Module.End.hasEigenvalue_of_hasEigenvector (x:=f)
    refine ⟨mem_eigenspace_iff.mpr ?_,fun w => s.nonzero44 (congrArg V.subtype w)⟩
    change r (raw44 p (pull33 F)) = _
    rw [s.raw44eq v,map_smul]
    have e : r (pull33 F) = f := DFunLike.congr_fun hr f
    rw [e]
  · have ht : (Real.sqrt p:ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 (by exact_mod_cast hp.pos)).ne'
    rw [(s.arith hp).2]
    simp only [u,Complex.ofReal_mul]
    field_simp

end Spec
end Estimate
end MX19
