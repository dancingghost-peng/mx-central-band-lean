import Divisor44
import Geometry44
import Pointwise44
import Adelic44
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
/-- Application of the BB analytic results only to a unitary cuspidal
component, at a specified unramified place, after absolute convergence. -/
def BBInput44 (C : Catalog44) :=
  ∀ {r : C.Label} {p : ℕ} {J s}, p.Prime → C.atPlace r p J s →
    2 ≤ C.rank r → C.rank r ≤ 5 → absolute44 (C.coeff r) →
    Nonempty (RawBB44 p (C.rank r*(C.rank r+1)/2) (C.coeff r))

structure Arithmetic44 where
  frob : Realization44
  gl : GLtwo44
  cat : Catalog44
  sym : Transfer44 gl cat
  rs : RS44 cat
  bb : BBInput44 cat
  primes : PNT44

theorem Voronoi44.lift {a : ℕ → ℂ} (B : Voronoi44 p a)
    (P : PNT44) (hp : p.Prime) (hz : a 0 = 0) (abs : absolute44 a)
    {x : ℝ} (J : Finset (Fin 5)) (j : 0 ∈ J) (deg : 2 ≤ J.card)
    (e : ∀ m, a (p^m) = (local41 J x m:ℂ)) : Nonempty (Lift41 p x) := by
  refine ⟨J,j,deg,a,hz,e,fun d => aux44 (p^d),?_,supply44 P hp,fun t => B.w (t^2),
    by simpa using B.normed,fun t => B.bounded _,abs,B.row hp hz abs⟩
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt hp.one_lt).eventually
    (eventually_gt_atTop p)] with d hd
  intro q hq
  obtain ⟨b,c⟩ := mem_filter.mp hq
  obtain ⟨u,v⟩ := Finset.mem_Ico.mp b
  exact ⟨c.1,u,v,ne_of_gt (lt_of_lt_of_le hd u)⟩

theorem Arithmetic44.maass (A : Arithmetic44) {ν : ℝ} {L : ℕ → ℝ}
    (sf : Squarefree n) (s : Source41 n false k ν F L) (hp : p.Prime) (v : ¬ p ∣ n)
    (t : ℝ) (ht : 0 < t) (nz : scaled31 F 1 t ≠ 0) (x : ℝ)
    (gt : 1 < |x|) (e : x+x⁻¹ = ratio41 F p t) : Nonempty (Lift41 p x) := by
  obtain ⟨B⟩ := s.transfer44 sf (A.gl.kim A.sym)
  obtain ⟨j,J,top,deg,atp⟩ := B.select hp v gt (e.trans (s.ratio hp ht nz))
  have abs := B.converges divisor44 A.rs j
  have lo : 2 ≤ A.cat.rank (B.parts j) := deg.trans_eq (A.cat.size atp)
  have hi : A.cat.rank (B.parts j) ≤ 5 := by
    rw [← A.cat.size atp]
    simpa using Finset.card_le_univ J
  obtain ⟨W⟩ := A.bb hp atp lo hi abs
  have small : A.cat.rank (B.parts j)*(A.cat.rank (B.parts j)+1)/2 ≤ 15 := by
    have l := Nat.mul_le_mul hi (Nat.add_le_add_right hi 1)
    omega
  refine (W.toVoronoi hp small).lift A.primes hp (A.cat.zero _) abs J top deg (fun m => ?_)
  exact (A.cat.euler hp atp m).trans (powerEq44 J (by
    intro u; norm_num [u] at gt) m)

theorem Arithmetic44.classical41 (A : Arithmetic44) (base : Valence43) : Classical41 where
  hol sf hk ev hp v := ⟨A.frob.deligne.cohom base sf hk ev hp v⟩
  maass := A.maass

end Spec
end Estimate
end MX19
