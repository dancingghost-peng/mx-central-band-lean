import Seeds34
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

/-- Local factor at a common unramified prime with trivial central characters. -/
def unram34 (a b : ℝ) (p : ℕ) (s : ℝ) : ℂ :=
  let x := (((p:ℝ)^(-s):ℝ):ℂ)
  (1 - a*b*x + ((a:ℂ)^2+(b:ℂ)^2-2)*x^2 - a*b*x^3 + x^4)⁻¹

theorem factor34 {a b c d t : ℂ} (ab : a*b=1) (cd : c*d=1) :
    (1-a*c*t)*(1-a*d*t)*(1-b*c*t)*(1-b*d*t) =
    1-(a+b)*(c+d)*t+((a+b)^2+(c+d)^2-2)*t^2-(a+b)*(c+d)*t^3+t^4 := by
  have r : a*b*c*d = 1 := by rw [ab,one_mul,cd]
  calc
    _ = 1-(a+b)*(c+d)*t+((a^2+b^2)*(c*d)+(c^2+d^2)*(a*b)+2*(a*b*c*d))*t^2-
        (a+b)*(c+d)*(a*b*c*d)*t^3+(a*b*c*d)^2*t^4 := by ring
    _ = _ := by
      rw [r,ab,cd]
      linear_combination -2*t^2*ab - 2*t^2*cd

structure EulerLimit34 (q r : ℕ) (L K : ℕ → ℝ) where
  fac : ℕ → ℝ → ℂ
  Lfun : ℝ → ℂ
  residue : ℂ
  regular : ∀ p, ContinuousAt (fac p) 1
  unit : ∀ p, fac p 1 ≠ 0
  other : ∀ p, ¬ p.Prime → ∀ s, fac p s = 1
  unram : ∀ p, p.Prime → ¬ p ∣ q → ¬ p ∣ r → ∀ s, fac p s = unram34 (L p) (K p) p s
  euler : ∀ s : ℝ, 1 < s → Tendsto (fun T : Finset ℕ => ∏ p ∈ T, fac p s) atTop (𝓝 (Lfun s))
  limit : Tendsto (fun s : ℝ => ((s:ℂ)-1)*Lfun s) (𝓝[>] 1) (𝓝 residue)

namespace EulerLimit34
variable {q r n : ℕ} {L K : ℕ → ℝ}
theorem compare (A : EulerLimit34 q q L L) (B : EulerLimit34 q r L K)
    (S : Finset ℕ) (e : ∀ p ∉ S, ∀ s, A.fac p s = B.fac p s) :
    A.residue * (∏ p ∈ S, B.fac p 1) = B.residue * (∏ p ∈ S, A.fac p 1) := by
  have m (s : ℝ) (hs : 1 < s) :
      A.Lfun s * (∏ p ∈ S, B.fac p s) = B.Lfun s * (∏ p ∈ S, A.fac p s) := by
    have u := (A.euler s hs).mul
      (tendsto_const_nhds (x:=(∏ p ∈ S, B.fac p s)))
    have v := (B.euler s hs).mul
      (tendsto_const_nhds (x:=(∏ p ∈ S, A.fac p s)))
    apply tendsto_nhds_unique_of_eventuallyEq u v
    filter_upwards [eventually_ge_atTop S] with T hT
    rw [← Finset.prod_sdiff hT (f:=fun p => A.fac p s),
        ← Finset.prod_sdiff hT (f:=fun p => B.fac p s)]
    have z : (∏ p ∈ T \ S, A.fac p s) = ∏ p ∈ T \ S, B.fac p s :=
      prod_congr rfl (fun p hp => e p (Finset.mem_sdiff.mp hp).2 s)
    rw [z];ring
  have t {r : ℕ} {K : ℕ → ℝ} (C : EulerLimit34 q r L K) :
      Tendsto (fun s => ∏ p ∈ S, C.fac p s) (𝓝[>] 1) (𝓝 (∏ p ∈ S, C.fac p 1)) :=
    tendsto_finsetProd S fun p _ => (C.regular p).continuousWithinAt
  apply tendsto_nhds_unique_of_eventuallyEq (A.limit.mul (t B)) (B.limit.mul (t A))
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [mul_assoc,mul_assoc,m s hs]

theorem separate (A : EulerLimit34 q q L L) (B : EulerLimit34 q r L K)
    (an : A.residue ≠ 0) (bz : B.residue = 0)
    (sf : Squarefree n) (hq : q ∣ n) (hr : r ∣ n) :
    ∃ p, p.Prime ∧ Nat.Coprime n p ∧ L p ≠ K p := by
  by_contra! hn
  have e (p) (hp : p ∉ n.primeFactors) (s) : A.fac p s = B.fac p s := by
    by_cases a : p.Prime
    · have u : ¬ p ∣ n := fun x => hp (Nat.mem_primeFactors.mpr ⟨a,x,sf.ne_zero⟩)
      have q' : ¬ p ∣ q := fun x => u (x.trans hq)
      have r' : ¬ p ∣ r := fun x => u (x.trans hr)
      rw [A.unram p a q' q',B.unram p a q' r',hn p a (a.coprime_iff_not_dvd.mpr u).symm]
    rw [A.other p a,B.other p a]
  have t := compare A B n.primeFactors e
  rw [bz,zero_mul] at t
  exact (mul_ne_zero an (Finset.prod_ne_zero_iff.mpr (fun p _ => B.unit p))) t
end EulerLimit34

variable {U : CuspSpace32} {n : ℕ} {h : Bool}
structure Rankin34 (S : Spectrum34 U) (C : Charts34 S) where
  packet : ∀ {q h}, Line34 S q h → ℕ
  conductor : ℕ → ℕ
  level : ∀ {q h}, Squarefree q → ∀ x : Line34 S q h, conductor (packet x) = q
  uniqueness : ∀ {q h}, Squarefree q → ∀ x y : Line34 S q h, (h=true → x.k = y.k) →
    packet x = packet y → ∃ c : ℂ, ∀ z, pull33 x.F z = c * pull33 y.F z
  pair : ∀ {q r h} (sq : Squarefree q) (sr : Squarefree r)
    (x : Line34 S q h) (y : Line34 S r h),
    EulerLimit34 q r (mult34 x.χ (C sq x).other) (mult34 y.χ (C sr y).other)
  pole : ∀ {q h} (sq : Squarefree q) (x : Line34 S q h), (pair sq sq x x).residue ≠ 0
  regular : ∀ {q r h} (sq : Squarefree q) (sr : Squarefree r)
    (x : Line34 S q h) (y : Line34 S r h), packet x ≠ packet y →
    (pair sq sr x y).residue = 0

namespace Spectrum34
variable (S : Spectrum34 U) (C : Charts34 S) (A : Rankin34 S C)

theorem line_unique (sf : Squarefree n) (x y : S.I n h) {k : ℕ}
    (hx : (S.block n h x.1).fits k) (hy : (S.block n h y.1).fits k)
    (c : ℂ) (eq : ∀ z, pull33 (S.form sf x) z = c * pull33 (S.form sf y) z) : x = y := by
  by_contra ne
  have u := S.ortho sf x y k hx hy ne
  have a := S.norm sf x
  have b := S.norm sf y
  rw [μ33,Ω33,pet33] at a b u
  have t (F : Field31) : ∫ z in region33 n, dot33 (S.form sf x) F z =
      c * ∫ z in region33 n, dot33 (S.form sf y) F z := by
    simp_rw [dot33,eq,mul_assoc,integral_const_mul]
  rw [t,b,mul_one] at u
  rw [t,u,zero_mul] at a
  exact zero_ne_one a

include A in
theorem sep {q r k : ℕ} (sq : Squarefree q) (sr : Squarefree r)
    (x : S.I q h) (y : S.I r h)
    (hx : (S.block q h x.1).fits k) (hy : (S.block r h y.1).fits k)
    (ne : (q,S.code x) ≠ (r,S.code y)) :
    A.packet (S.line sq x) ≠ A.packet (S.line sr y) := by
  intro e
  have level := (A.level sq (S.line sq x)).symm.trans
    ((congrArg A.conductor e).trans (A.level sr (S.line sr y)))
  subst r
  obtain ⟨c,t⟩ := A.uniqueness sq _ _ (fun hh => (hx hh).trans (hy hh).symm) e
  exact ne (by rw [S.line_unique sq x y hx hy c t])

theorem newforms (A : Rankin34 S C) : Newforms33 (S.seeds C) where
  hecke sf _ _ t := S.primes C sf t
  fricke sf _ _ _ t := S.fricke C sf t
  distinct := by
    intro N sf q r hq hr h k f g hf hg ne
    have sq := sf.squarefree_of_dvd hq
    have sr := sf.squarefree_of_dvd hr
    obtain ⟨x,rfl,hx⟩ := S.listed C hf
    obtain ⟨y,rfl,hy⟩ := S.listed C hg
    rw [S.lcode C sq,S.lcode C sr]
    have t := S.sep C A sq sr x y hx hy ne
    exact EulerLimit34.separate _ _ (A.pole sq (S.line sq x))
      (A.regular sq sr _ _ t) sf hq hr

theorem joint (A : Rankin34 S C) :
    Fresh33 (S.seeds C) U ∧ Newforms33 (S.seeds C) := ⟨S.fresh C,S.newforms C A⟩
end Spectrum34

end Spec

end Estimate
end MX19
