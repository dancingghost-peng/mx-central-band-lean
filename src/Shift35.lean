import Copies35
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
variable {U : CuspSpace32} {m n p q r d e k : ℕ} {h : Bool} {F G : Field31}

theorem scaledSub35 (u : Cont35 F) (v : Cont35 G) (hm : 0 < m) {t : ℝ} (ht : 0 < t) :
    scaled31 (F-G) m t = scaled31 F m t - scaled31 G m t := by
  have hy : 0 < t/m := by positivity
  have a : Continuous (tone31 m) := by unfold tone31;fun_prop
  unfold scaled31 four31
  simp only [Pi.sub_apply,mul_sub]
  rw [intervalIntegral.integral_sub (f:=fun x => tone31 m x * F x (t/m))
    (g:=fun x => tone31 m x * G x (t/m))
    ((a.mul (u _ hy)).intervalIntegrable _ _)
    ((a.mul (v _ hy)).intervalIntegrable _ _),mul_sub]

theorem goodShift35 [Fact p.Prime] (u : Period35 F) (v : Cont35 F)
    (w : Period35 G) (a : Cont35 G) (eq : ∀ z, pull33 G z = action33 p F z)
    (hm : 0 < m) {t : ℝ} (ht : 0 < t) :
    scaled31 G m t = (Real.sqrt p:ℂ) *
      (scaled31 F (p*m) t + if p ∣ m then scaled31 F (m/p) t else 0) := by
  have hp := (Fact.out (p:=p.Prime)).pos
  have e (z : ℍ) : pull33 (G - dilate31 p F) z = lowerSum35 p F z := by
    change pull33 G z - pull33 (dilate31 p F) z = _
    rw [eq,action33,add_sub_cancel_left]
    rfl
  have c : Cont35 (dilate31 p F) := by
    intro y hy
    exact (v (p*y) (by positivity)).comp (show Continuous (fun x : ℝ => p*x) by fun_prop)
  have b : Period35 (G - dilate31 p F) := by
    intro y hy x
    change G (x+1) y - F (p*(x+1)) (p*y) = G x y - F (p*x) (p*y)
    have h₁ : G (x+1) y = G x y := w _ hy x
    have h₂ : F (p*x+p*1) (p*y) = F (p*x) (p*y) := (u (p*y) (by positivity)).nat_mul p _
    rw [h₁,mul_add,h₂]
  have s := lowerProj35 u v b (fun y hy => (a y hy).sub (c y hy)) e hm ht
  rw [scaledSub35 a c hm ht,project31 u v hp hm ht] at s
  rw [sub_eq_iff_eq_add.mp s,mul_add]
  split <;> simp

theorem badShift35 [Fact p.Prime] (u : Period35 F) (v : Cont35 F)
    (w : Period35 G) (a : Cont35 G)
    (eq : ∀ z, (Real.sqrt p:ℂ) * pull33 G z = lowerSum35 p F z)
    (hm : 0 < m) {t : ℝ} (ht : 0 < t) :
    scaled31 G m t = scaled31 F (p*m) t := by
  let c : ℂ := Real.sqrt p
  have b : Period35 (c • G) := by
    intro y hy x
    exact congrArg (c * ·) (w y hy x)
  have s := lowerProj35 u v b (fun y hy => (a y hy).const_mul c) eq hm ht
  rw [scaledSmul35] at s
  have := (Fact.out (p:=p.Prime)).pos
  exact mul_left_cancel₀ (show c ≠ 0 from Complex.ofReal_ne_zero.mpr (by positivity)) s

namespace Piece34.Extra35
variable {P : Piece34 U n h} {a : Cusp33 U} {sf : Squarefree n} (D : P.Extra35 a sf)

structure Raw where
  periodic : ∀ x : P.K, Period35 (P.φ x)
  cont : ∀ x : P.K, Cont35 (P.φ x)
  first : P.K → ℂ
  shape : ∀ x : P.K, ∀ t : ℝ, 0 < t →
    scaled31 (P.φ x) 1 t = first x * shape31 h P.k P.ν t
  bad : ∀ (x : P.K) (p : ℕ) [hp : Fact p.Prime] (v : p ∣ n) (z : ℍ),
    (Real.sqrt p:ℂ) * pull33 (P.φ (D.A (some ⟨p,hp.out,v⟩) x)) z =
      lowerSum35 p (P.φ x) z

def fromRaw (b : D.Raw) : D.Fourier where
  periodic := b.periodic
  cont := b.cont
  first := b.first
  shape := b.shape
  shift := by
    intro x p hp m hm t ht
    let _ : Fact p.Prime := ⟨hp⟩
    let y := D.primeOp p hp x
    by_cases u : n.Coprime p
    · have e (z : ℍ) : pull33 (P.φ y) z = action33 p (P.φ x) z := by
        unfold y primeOp
        rw [dif_pos u]
        exact P.hecke p u x z
      rw [scale,if_pos u]
      have q := goodShift35 (b.periodic x) (b.cont x) (b.periodic y) (b.cont y) e hm ht
      by_cases v : p ∣ m
      · rw [if_pos (And.intro u v)]
        rw [if_pos v] at q
        exact q
      rw [if_neg (fun t => v t.2)]
      rw [if_neg v] at q
      exact q
    have v : p ∣ n := by by_contra w;exact u (hp.coprime_iff_not_dvd.mpr w).symm
    have e (z : ℍ) : (Real.sqrt p:ℂ) * pull33 (P.φ y) z = lowerSum35 p (P.φ x) z := by
      unfold y primeOp
      rw [dif_neg u]
      exact b.bad x p v z
    rw [scale,if_neg u,if_neg (fun v => u v.1),Complex.ofReal_one,one_mul,add_zero]
    exact badShift35 (b.periodic x) (b.cont x) (b.periodic y) (b.cont y) e hm ht
end Piece34.Extra35

end Spec

end Estimate
end MX19
