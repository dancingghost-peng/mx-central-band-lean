import Volume38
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

theorem reps38 (sf : Squarefree n) :
    ∃ t : Set G33, t.Finite ∧ ∀ a : G33, ∃ b ∈ t, a*b⁻¹ ∈ Gamma0 n := by
  refine sqind33 (P:=fun m => ∃ t : Set G33, t.Finite ∧ ∀ a : G33, ∃ b ∈ t,
    a*b⁻¹ ∈ Gamma0 m) ⟨{1},finite_singleton _,fun a => ⟨1,rfl,gamma33.mpr (by simp)⟩⟩ ?_ sf
  rintro q p u hp ⟨t,fin,w⟩
  have : Fact p.Prime := ⟨hp⟩
  let r := gammaRep33 q p
  refine ⟨⋃ i, (fun b => r i * b) '' t, finite_iUnion (fun i => fin.image _),?_⟩
  intro a
  obtain ⟨b,hb,v⟩ := w a
  obtain ⟨i,e⟩ := choose33 (Nat.coprime_of_squarefree_mul u) v
  refine ⟨r i*b,mem_iUnion.mpr ⟨i,b,hb,rfl⟩,?_⟩
  rw [mul_inv_rev,← mul_assoc]
  exact e

theorem translateEq38 (u : Autom33 n h k f) {a b : G33}
    (e : a*b⁻¹ ∈ Gamma0 n) : Slash33 h k a f = Slash33 h k b f := by
  have j := autoi33.mp u _ e
  funext z
  have t := slashprod33 h k (a*b⁻¹) b f z
  simpa only [inv_mul_cancel_right,j] using t

theorem oneSlash38 (h : Bool) (k : ℕ) (f : ℍ → ℂ) : Slash33 h k 1 f = f := by
  funext z
  have e : hd33 1 z = 1 := by
    change ((0:ℤ):ℂ)*z+((1:ℤ):ℂ) = 1
    simp
  simp [Slash33,e,phase33]

theorem normSlash38 (h : Bool) (k : ℕ) (f : ℍ → ℂ) (a : G33) (z : ℍ) :
    ‖Slash33 h k a f z‖ = ‖f (a • z)‖ := by
  let u := phase33 h k (hd33 a z)
  have q : ‖u‖*‖u‖ = 1 := by
    simpa only [norm_mul,norm_star,norm_one] using congrArg norm (unitphase33 h k (hd33 a z))
  have e : ‖u‖ = 1 := by nlinarith [norm_nonneg u]
  rw [Slash33,norm_mul,norm_star,e,one_mul]

def Fall38 (f : ℍ → ℂ) := ∃ C : ℝ, ∀ z : ℍ, ‖f z‖*z.im ≤ C

theorem bounded38 (sf : Squarefree n) (u : Autom33 n h k f)
    (v : ∀ a, Fall38 (Slash33 h k a f)) :
    ∃ C : ℝ, ∀ z : ℍ, ‖f z‖ ≤ C := by
  obtain ⟨t,fin,w⟩ := reps38 sf
  unfold Fall38 at v
  choose C b using v
  obtain ⟨M,hM⟩ := (fin.image C).bddAbove
  refine ⟨2*M,fun z => ?_⟩
  obtain ⟨a,q⟩ := exists_smul_mem_fd z
  obtain ⟨r,hr,e⟩ := w a⁻¹
  have m := (b r (a • z)).trans (hM (mem_image_of_mem C hr))
  rw [← translateEq38 u e,normSlash38,inv_smul_smul] at m
  nlinarith [mul_le_mul_of_nonneg_left (high38 q).le (norm_nonneg (f z))]

theorem square38 (sf : Squarefree n) (u : Autom33 n h k f) (c : Continuous f)
    (v : ∀ a, Fall38 (Slash33 h k a f)) :
    MemLp f 2 (volume.restrict (region33 n)) := by
  have : IsFiniteMeasure (volume.restrict (region33 n)) :=
    ⟨by rw [Measure.restrict_apply_univ];exact volumeLevel38 sf⟩
  obtain ⟨C,b⟩ := bounded38 sf u v
  exact MemLp.of_bound c.aestronglyMeasurable C (Eventually.of_forall b)

end Spec
end Estimate
end MX19
