import Euler34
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
open scoped ComplexInnerProductSpace
open Module

structure Band34 (U : CuspSpace32) (n : ℕ) (h : Bool) where
  k : ℕ
  ν : ℝ
  d : ℕ
  φ : Vec34 d →ₗ[ℂ] Field31
  mem : ∀ x, φ x ∈ U n h k
  iso : ∀ x y, pet32 (μ33 n) (φ x) (φ y) = ⟪y,x⟫
  coeff : Field31 → Vec34 d
  dual : ∀ G ∈ U n h k, ∀ x, pet32 (μ33 n) G (φ x) = ⟪x,coeff G⟫
  T : Op34 n → Module.End ℂ (Vec34 d)
  commute : Pairwise (Function.onFun Commute T)
  hecke : ∀ (p : ℕ) [Fact p.Prime] (cp : Nat.Coprime n p) (x : Vec34 d) z,
    pull33 (φ (T (some ⟨p,Fact.out,cp⟩) x)) z = action33 p (φ x) z
  fricke : ∀ hn : n ≠ 0, ∀ x z,
    pull33 (φ x) (W33 hn z) = phase33 h k z * pull33 (φ (T none x)) z


variable {U : CuspSpace32} {R : Ambient33} {n p : ℕ} {h : Bool}
def Band34.fits (P : Band34 U n h) (k : ℕ) := h=true → P.k = k

structure Resolution34 (U : CuspSpace32) where
  maass : ∀ n k l, U n false k = U n false l
  block : ∀ n h, ℕ → Band34 U n h
  finite : ∀ n, Squarefree n → ∀ h (A : ℝ), {i | (block n h i).d ≠ 0 ∧
    (if h then ((block n h i).k:ℝ) ≤ A else (block n h i).ν ≤ A^2)}.Finite
  bounds : ∀ {n}, Squarefree n → ∀ {h i}, (block n h i).d ≠ 0 →
    (if h then 2 ≤ (block n h i).k ∧ Even (block n h i).k else -(7/64)^2 ≤ (block n h i).ν)
  orth : ∀ {n}, Squarefree n → ∀ {h k i j}, (block n h i).fits k → (block n h j).fits k →
    i ≠ j → ∀ x y, pet32 (μ33 n) ((block n h i).φ x) ((block n h j).φ y) = 0
  resolve : ∀ {n}, Squarefree n → ∀ {h k G}, G ∈ U n h k → ∀ ε : ℝ, 0 < ε →
    ∃ t : Finset ℕ, (∀ i ∈ t, (block n h i).fits k) ∧
      (∫ z in region33 n, ‖pull33 G z -
        ∑ i ∈ t, pull33 ((block n h i).φ ((block n h i).coeff G)) z‖^2) < ε
  weight : ∀ m p, Squarefree (m*p) → p.Prime → ∀ h i, (block m h i).k = (block (m*p) h i).k
  up : ∀ m p, Squarefree (m*p) → p.Prime → ∀ h i b x, ∃ y, ∀ z,
    pull33 (dilate31 (next33 b p) ((block m h i).φ x)) z =
      pull33 ((block (m*p) h i).φ y) z

theorem petCongr34 {F G : Field31} (n : ℕ) (H : Field31) (e : ∀ z, pull33 F z = pull33 G z) :
    pet32 (μ33 n) F H = pet32 (μ33 n) G H := by
  rw [μ33,Ω33,pet33,pet33]
  simp_rw [dot33,e]

theorem subpair34 (a : Regular33 R) (sf : Squarefree n) {k : ℕ} {F G H : Field31}
    (f : F ∈ atLevel33 R n h k) (g : G ∈ atLevel33 R n h k) (u : H ∈ atLevel33 R n h k) :
    pet32 (μ33 n) (F-G) H = pet32 (μ33 n) F H - pet32 (μ33 n) G H := by
  rw [μ33,Ω33,pet33,pet33,pet33,← integral_sub ((cusp33 a).forms.int sf f u)
    ((cusp33 a).forms.int sf g u)]
  apply integral_congr_ae
  filter_upwards with z
  change (pull33 F z - pull33 G z) * _ = _
  exact sub_mul _ _ _

theorem submem34 {k : ℕ} {F G : Field31}
    (f : F ∈ atLevel33 R n h k) (g : G ∈ atLevel33 R n h k) :
    F-G ∈ atLevel33 R n h k := by
  refine ⟨(R h k).sub_mem f.1 g.1,?_⟩
  intro b hb z
  change pull33 F _ - pull33 G _ = _ * (pull33 F _ - pull33 G _)
  rw [f.2 b hb,g.2 b hb,mul_sub]

namespace Resolution34
variable (D : Resolution34 (atLevel33 R))

theorem vanishes (sf : Squarefree n) {k : ℕ} {G : Field31}
    (g : G ∈ atLevel33 R n h k)
    (zero : ∀ i, (D.block n h i).fits k → ∀ x,
      pet32 (μ33 n) G ((D.block n h i).φ x) = 0) :
    pet32 (μ33 n) G G = 0 := by
  have e (i) (u : (D.block n h i).fits k) : (D.block n h i).coeff G = 0 := by
    have w : G ∈ atLevel33 R n h (D.block n h i).k := by
      cases h
      · rw [D.maass n _ k];exact g
      · rw [u rfl];exact g
    have t := zero i u ((D.block n h i).coeff G)
    rw [(D.block n h i).dual _ w] at t
    exact inner_self_eq_zero.mp t
  have z : (∫ x in region33 n, ‖pull33 G x‖^2) = 0 := by
    have hn : 0 ≤ ∫ x in region33 n, ‖pull33 G x‖^2 := integral_nonneg (fun _ => sq_nonneg _)
    by_contra ne
    obtain ⟨t,ht,u⟩ := D.resolve sf g _ (lt_of_le_of_ne hn (Ne.symm ne))
    have b (x : ℍ) : ∑ i ∈ t, pull33 ((D.block n h i).φ ((D.block n h i).coeff G)) x = 0 := by
      apply sum_eq_zero
      intro i hi
      rw [e i (ht i hi),map_zero];rfl
    simp only [b,sub_zero,lt_self_iff_false] at u
  have m (x : ℍ) : dot33 G G x = ((‖pull33 G x‖^2:ℝ):ℂ) := by
    simp [dot33,Complex.mul_conj,Complex.sq_norm]
  rw [μ33,Ω33,pet33]
  simp_rw [m,integral_complex_ofReal,z,Complex.ofReal_zero]
end Resolution34

end Spec

end Estimate
end MX19
