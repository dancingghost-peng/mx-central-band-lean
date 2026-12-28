import Weight33
open Finset
open MeasureTheory Real FourierTransform
open scoped FourierTransform ContDiff
noncomputable section
namespace MX19
set_option autoImplicit false
set_option maxHeartbeats 2200000
open MX18
open Filter
open MX
open scoped Classical
namespace Estimate


namespace Spec
open Set

open scoped Topology
open scoped MatrixGroups UpperHalfPlane Modular Pointwise
open CongruenceSubgroup ModularGroup

def combo33 (t : Finset ℕ) (c : ℕ → ℂ) (F : ℕ → Field31) : Field31 :=
  fun x y => ∑ i ∈ t, c i * F i x y

structure Fresh33 (s : Seeds32) (U : CuspSpace32) : Prop where
  prim : ∀ {n}, Squarefree n → ∀ {h k f}, rightWeight32 s n h k f →
    New33 U n h k ((s n h).F f)
  norm : ∀ {n}, Squarefree n → ∀ {h f}, keep32 s n h f →
    pet32 (μ33 n) ((s n h).F f) ((s n h).F f) = 1
  approx : ∀ {n}, Squarefree n → ∀ {h k G}, New33 U n h k G → ∀ ε : ℝ, 0 < ε →
    ∃ (t : Finset ℕ) (c : ℕ → ℂ), (∀ i ∈ t, rightWeight32 s n h k i) ∧
      (∫ z in region33 n, ‖pull33 G z - pull33 (combo33 t c (s n h).F) z‖^2) < ε
variable {U : CuspSpace32} {J : Factors33} {n p k : ℕ} {h : Bool} {F G : Field31}

variable {s : Seeds32}
theorem zeroapprox33 (a : Forms33 U phase33) (sf : Squarefree n)
    (f : F ∈ U n h k) (g : G ∈ U n h k) (hg : pet32 (μ33 n) F G = 0) :
    ‖pet32 (μ33 n) G G‖ ≤ ∫ z in region33 n, ‖pull33 G z - pull33 F z‖^2 := by
  have ht := swap33 n G F
  rw [hg,star_zero] at ht
  have ig := a.int sf g g
  have i := a.int sf f f
  have x := a.int sf f g
  have y := a.int sf g f
  rw [μ33,Ω33,pet33] at ht hg ⊢
  have eq (V : Field31) (z : ℍ) : dot33 V V z = ((‖pull33 V z‖^2:ℝ):ℂ) := by
    simp [dot33,Complex.mul_conj,Complex.sq_norm]
  have add (z : ℍ) : ((‖pull33 G z - pull33 F z‖^2:ℝ):ℂ) =
      dot33 G G z - dot33 G F z - dot33 F G z + dot33 F F z := by
    rw [← Complex.normSq_eq_norm_sq,← Complex.mul_conj]
    simp only [dot33,← Complex.star_def,star_sub]
    ring
  have t : ((∫ z in region33 n, ‖pull33 G z - pull33 F z‖^2:ℝ):ℂ) =
      ((∫ z in region33 n, ‖pull33 G z‖^2:ℝ):ℂ) + ((∫ z in region33 n, ‖pull33 F z‖^2:ℝ):ℂ) := by
    simp_rw [← integral_complex_ofReal,add,← eq]
    have p : Integrable (fun z => dot33 G G z - dot33 G F z) (volume.restrict (region33 n)) := ig.sub y
    have r : Integrable (fun z => dot33 G G z - dot33 G F z - dot33 F G z)
        (volume.restrict (region33 n)) := p.sub x
    rw [integral_add r i,integral_sub p x,integral_sub ig y,← ht,hg,
      sub_zero,sub_zero]
  rw [← Complex.ofReal_add] at t
  simp_rw [eq]
  rw [integral_complex_ofReal,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (integral_nonneg fun z => sq_nonneg _),Complex.ofReal_injective t]
  exact le_add_of_nonneg_right (integral_nonneg fun _ => sq_nonneg _)

theorem fresh33 (a : Forms33 U phase33) (b : Fresh33 s U) : Primitive33 s U where
  member sf _ _ _ hf := (b.prim sf hf).1
  norm := b.norm
  total := by
    intro n sf h k G hg orth
    by_contra hn
    obtain ⟨t,c,mem,lt⟩ := b.approx sf hg _ (norm_pos_iff.mpr hn)
    have m := fun i hi => (b.prim sf (mem i hi)).1
    have u := a.linear n h k t c (s n h).F m
    apply (not_le.mpr lt)
    refine zeroapprox33 a sf u hg.1 ?_
    rw [μ33,Ω33,pet33]
    have e (z : ℍ) : dot33 (combo33 t c (s n h).F) G z =
        ∑ i ∈ t, c i * dot33 ((s n h).F i) G z := by
      simp only [dot33,combo33,pull33,sum_mul,mul_assoc]
    simp_rw [e]
    rw [integral_finsetSum _ (fun i hi => (a.int sf (m i hi) hg.1).const_mul _)]
    apply sum_eq_zero
    intro i hi
    have l := orth i (mem i hi)
    rw [μ33,Ω33,pet33] at l
    rw [integral_const_mul,l,mul_zero]

end Spec

end Estimate
end MX19
