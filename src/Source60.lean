import Lane60
import Split49
open Finset Filter
noncomputable section
namespace MX60
open MX59 MX49
open MX MX18 MX19 MX19.Estimate MX19.Estimate.Spec MX58
open scoped FourierTransform ContDiff Classical SchwartzMap
open Real MeasureTheory FourierTransform
set_option autoImplicit false
set_option maxHeartbeats 5400000
set_option maxRecDepth 18000

structure Scene where
  X : ℕ
  K : MX48.Scale
  N : MX48.Scale
  Q : MX48.Scale
  M : MX48.Scale
  U : ℕ
  R : ℕ
  S : Finset ℕ
  C : Finset ℕ
  xp : 0 < X
  hQ : 4 ≤ Q.n
  short : ∀ j ∈ S, j.Prime ∧ j.Coprime X
  aux : ∀ c ∈ C, c.Prime ∧ c.Coprime X ∧ ∀ j ∈ S, c < j

structure Tuple where
  r : ℤ
  j : ℕ
  l : ℕ
  c : ℕ
  e : ℕ
  d : ℕ
  f : ℕ
  u : ℕ
  v : ℕ
  deriving DecidableEq

namespace Tuple
variable (b : Tuple)
def P := b.j.lcm b.l
def B := (b.c*b.d).lcm (b.e*b.f)
def V := b.u.lcm b.v
def T₁ := b.c*b.d*b.u
def T₂ := b.e*b.f*b.v
def g := b.j.gcd b.l
def j₀ := if b.j = b.l then 1 else b.j
def l₀ := if b.j = b.l then 1 else b.l
def diff (x : ℤ × ℤ) : ℤ := ((b.c*b.l₀:ℕ):ℤ)*x.1-((b.e*b.j₀:ℕ):ℤ)*x.2
def stamp (x : ℤ × ℤ) := (decide (b.diff x < 0),Nat.log 2 (b.diff x).natAbs)
def compatible := ∃ a a' : ℤ, (b.T₁:ℤ) ∣ a ∧ (b.T₂:ℤ) ∣ a' ∧
    (b.j:ℤ)+b.r*a=b.l+b.r*a'
def coeff : ℂ := (ArithmeticFunction.moebius b.d:ℂ)*(ArithmeticFunction.moebius b.f:ℂ)*
  ((ArithmeticFunction.moebius b.u:ℂ)*(ArithmeticFunction.moebius b.v:ℂ))
theorem coeff_le : ‖b.coeff‖ ≤ 1 := by
  simp only [coeff,norm_mul]
  exact mul_le_one₀ (mul_le_one₀ (mob_bound _) (norm_nonneg _) (mob_bound _))
    (by positivity) (mul_le_one₀ (mob_bound _) (norm_nonneg _) (mob_bound _))
end Tuple

namespace Scene
variable (s : Scene)
def side := s.C.biUnion fun c => (c.divisors ×ˢ s.X.divisors).image fun p => (c,p)
def pool := (((both s.R).erase 0) ×ˢ ((s.S ×ˢ s.S) ×ˢ (s.side ×ˢ s.side))).image fun x =>
  Tuple.mk x.1 x.2.1.1 x.2.1.2 x.2.2.1.1 x.2.2.2.1 x.2.2.1.2.1 x.2.2.2.2.1
    x.2.2.1.2.2 x.2.2.2.2.2
def paths := s.pool.filter fun b => b.c ≤ b.e ∧ b.r.natAbs.Coprime b.P ∧ b.compatible
def support (b : Tuple) := (MX49.plane s.U).filter fun x => b.diff x ≠ 0
def stamps (b : Tuple) := (s.support b).image b.stamp
abbrev Input := ↥(s.paths.sigma s.stamps)

structure Valid (b : Tuple) : Prop where
  hn : b.r ≠ 0
  size : b.r.natAbs ≤ s.R
  hj : b.j ∈ s.S
  hl : b.l ∈ s.S
  hc : b.c ∈ s.C
  he : b.e ∈ s.C
  hd : b.d ∣ b.c
  hf : b.f ∣ b.e
  hu : b.u ∣ s.X
  hv : b.v ∣ s.X
  ord : b.c ≤ b.e
  clean : b.r.natAbs.Coprime b.P
  sol : b.compatible

theorem valid {b : Tuple} (hb : b ∈ s.paths) : s.Valid b := by
  obtain ⟨h,ho,hr,hs⟩ := mem_filter.mp hb
  obtain ⟨⟨r,⟨j,l⟩,⟨c,d,u⟩,⟨e,f,v⟩⟩,hp,rfl⟩ := mem_image.mp h
  simp only [mem_product,side,mem_biUnion,mem_image,Prod.mk.injEq,
    Nat.mem_divisors] at hp
  obtain ⟨hn,⟨hj,hl⟩,ha,hb⟩ := hp
  obtain ⟨hp,hq⟩ := mem_both.mp hn
  refine ⟨Int.natAbs_pos.mp hp,hq,hj,hl,?_,?_,?_,?_,?_,?_,ho,hr,hs⟩ <;> dsimp only <;> grind
end Scene

end MX60
