import Cross33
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

theorem unitphase33 (h : Bool) (k : ℕ) (t : ℂ) :
    phase33 h k t * star (phase33 h k t) = 1 := by
  by_cases e : t = 0
  · simp [e,phase33]
  have v : star t ≠ 0 := star_ne_zero.mpr e
  rw [phase33,if_neg e,star_pow,star_div₀,star_star,← mul_pow]
  rw [show t / star t * (star t / t) = 1 by field_simp,one_pow]

theorem symphase33 {n : ℕ} (sf : Squarefree n) (h : Bool) (k : ℕ) (z : ℍ) :
    phase33 h k (W33 sf.ne_zero z:ℂ) = star (phase33 h k (z:ℂ)) := by
  have u := z.ne_zero
  have uz := (W33 sf.ne_zero z).ne_zero
  have v : star (z:ℂ) ≠ 0 := star_ne_zero.mpr u
  have a : (n:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr sf.ne_zero
  rw [phase33,phase33,if_neg uz,if_neg u,star_pow,star_div₀,star_star,wcoe33,star_div₀,
    star_mul,star_neg,star_one,star_natCast]
  congr 1
  field_simp

structure Cusp33 (U : CuspSpace32) : Prop where
  auto : ∀ {n}, Squarefree n → ∀ {h k F}, F ∈ U n h k →
    ∀ g ∈ Gamma0 n, ∀ z : ℍ, pull33 F (g • z) = phase33 h k (hd33 g z) * pull33 F z
  lp : ∀ {n}, Squarefree n → ∀ {h k F}, F ∈ U n h k →
    MemLp (pull33 F) 2 (volume.restrict (region33 n))
  linear : ∀ n h k, ∀ (t : Finset ℕ) (c : ℕ → ℂ) (F : ℕ → Field31),
    (∀ d ∈ t, F d ∈ U n h k) → (fun x y => ∑ d ∈ t, c d * F d x y) ∈ U n h k
  up : ∀ {n p}, Squarefree (n*p) → p.Prime → ∀ {h k F}, F ∈ U n h k →
    ∀ b, dilate31 (next33 b p) F ∈ U (n*p) h k
  fricke : ∀ {n} (sf : Squarefree n), ∀ {h k F}, F ∈ U n h k →
    ∃ G ∈ U n h k, ∀ z, pull33 F (W33 sf.ne_zero z) = phase33 h k (z:ℂ) * pull33 G z
  trace : ∀ {n p} [Fact p.Prime], Squarefree (n*p) → ∀ {h k G}, G ∈ U (n*p) h k →
    ∃ H ∈ U n h k, ∀ z, pull33 H z =
      ∑ i, star (phase33 h k (hd33 (gammaRep33 n p i) z)) * pull33 G (gammaRep33 n p i • z)


theorem Cusp33.forms {U : CuspSpace32} (a : Cusp33 U) : Forms33 U phase33 where
  phase := unitphase33
  one := by intros;simp [phase33]
  symm := symphase33
  auto := a.auto
  lp := a.lp
  linear := a.linear
  up := a.up
  fricke := a.fricke
  trace := a.trace

end Spec

end Estimate
end MX19
