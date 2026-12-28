import Row34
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

variable {U : CuspSpace32} {n : ℕ} {h : Bool}
namespace Spectrum34
variable (S : Spectrum34 U) (C : Charts34 S)

def seeds : Seeds32 := fun n h =>
  { live := S.live n h
    fresh := fun _ => True
    k := fun i => (S.read C n h i).k
    ν := fun i => (S.read C n h i).ν
    F := fun i => (S.read C n h i).F
    L := fun i => (S.read C n h i).L
    odd := fun i => (S.read C n h i).odd
    finite := S.short C n h
    admissible := by
      rintro _ ⟨sf,j,rfl⟩
      rw [S.read_code C sf]
      exact S.bounds sf (S.size sf j)
    periodic := by
      rintro _ ⟨sf,j,rfl⟩
      rw [S.read_code C sf]
      exact (C sf (S.line sf j)).periodic
    cont := by
      rintro _ ⟨sf,j,rfl⟩
      rw [S.read_code C sf]
      exact (C sf (S.line sf j)).cont
    separation := by
      rintro _ ⟨sf,j,rfl⟩ m hm
      rw [S.read_code C sf]
      let D := C sf (S.line sf j)
      exact ⟨D.first * ((S.row C sf j).L m:ℂ),D.coeff m hm⟩
    eigen := by
      rintro _ ⟨sf,j,rfl⟩ _ m hm t ht
      rw [S.read_code C sf]
      let x := S.line sf j
      let D := C sf x
      change scaled31 x.F m t = scaled31 x.F 1 t * (mult34 x.χ D.other m:ℂ)
      rw [D.coeff m hm t ht,D.coeff 1 (by decide) t ht,D.one]
      push_cast;ring
    euler := by
      intro i u _
      have m : S.live n h i := u
      rw [read,dif_pos m]
      exact (C m.1 (S.line m.1 m.2.choose)).euler
    law := by
      rintro _ ⟨sf,j,rfl⟩ _
      rw [S.read_code C sf]
      exact (C sf (S.line sf j)).law }

theorem fcode (sf : Squarefree n) (j : S.I n h) :
    (S.seeds C n h).F (S.code j) = S.form sf j := by
  change (S.read C n h (S.code j)).F = _
  rw [S.read_code C sf];rfl

theorem lcode (sf : Squarefree n) (j : S.I n h) :
    (S.seeds C n h).L (S.code j) =
      mult34 (S.line sf j).χ (C sf (S.line sf j)).other := by
  change (S.read C n h (S.code j)).L = _
  rw [S.read_code C sf];rfl

theorem rights (sf : Squarefree n) (j : S.I n h) (k : ℕ) :
    rightWeight32 (S.seeds C) n h k (S.code j) ↔ (S.block n h j.1).fits k := by
  have t : keep32 (S.seeds C) n h (S.code j) := ⟨⟨sf,j,rfl⟩,trivial⟩
  rw [rightWeight32,and_iff_right t]
  change (h=true → (S.read C n h (S.code j)).k = k) ↔ _
  rw [S.read_code C sf];rfl

theorem listed {k j : ℕ} (t : rightWeight32 (S.seeds C) n h k j) :
    ∃ i : S.I n h, S.code i = j ∧ (S.block n h i.1).fits k := by
  obtain ⟨sf,i,rfl⟩ := (show S.live n h j from t.1.1)
  exact ⟨i,rfl,(S.rights C sf i k).mp t⟩

theorem primes (sf : Squarefree n) {j : ℕ} (t : keep32 (S.seeds C) n h j) :
    GoodEigen33 n ((S.seeds C n h).F j) ((S.seeds C n h).L j) := by
  obtain ⟨_,i,rfl⟩ := (show S.live n h j from t.1)
  rw [S.fcode C sf,S.lcode C sf]
  exact (S.line sf i).good _

theorem fricke (sf : Squarefree n) {k j : ℕ} (t : rightWeight32 (S.seeds C) n h k j) :
    Reflect33 n h k ((S.seeds C n h).F j) := by
  obtain ⟨i,rfl,w⟩ := S.listed C t
  rw [S.fcode C sf]
  have e := (S.line sf i).flip
  cases h
  · simpa only [Reflect33,phase33,Bool.false_eq_true,if_false] using! e
  · rw [← w rfl];exact e


theorem pieceExpansion (sf : Squarefree n) {k : ℕ} {G : Field31} (g : New33 U n h k G)
    {i : ℕ} (f : (S.block n h i).fits k) :
    ∃ c : (S.block n h i).Num → ℂ,
      ∀ z, pull33 ((S.block n h i).φ ((S.block n h i).coeff G)) z =
        ∑ j, c j * pull33 (S.form sf (h:=h) ⟨i,j⟩) z := by
  let P := S.block n h i
  have u := P.projK ((P.fitNew S.maass f G).mpr g)
  let x : P.K := ⟨P.coeff G,u⟩
  let B := (S.pick sf h i).B
  refine ⟨fun j => B.repr x j,?_⟩
  intro z
  let q : P.K →ₗ[ℂ] ℂ :=
    { toFun := fun y => pull33 (P.φ y.val) z
      map_add' := by
        intro b c
        rw [Submodule.coe_add,map_add]
        rfl
      map_smul' := by
        intro c y
        rw [Submodule.coe_smul,map_smul]
        rfl }
  have t := congrArg q (B.sum_repr x)
  rw [map_sum] at t
  simp only [map_smul,smul_eq_mul] at t
  exact t.symm

theorem approximation (sf : Squarefree n) {k : ℕ} {G : Field31} (g : New33 U n h k G)
    (ε : ℝ) (he : 0 < ε) :
    ∃ (t : Finset ℕ) (c : ℕ → ℂ), (∀ i ∈ t, rightWeight32 (S.seeds C) n h k i) ∧
      (∫ z in region33 n, ‖pull33 G z - pull33 (combo33 t c (S.seeds C n h).F) z‖^2) < ε := by
  obtain ⟨t,w,lt⟩ := S.resolve sf g.1 ε he
  have aux (i : ℕ) : ∃ c : (S.block n h i).Num → ℂ, i ∈ t →
      ∀ z, pull33 ((S.block n h i).φ ((S.block n h i).coeff G)) z =
        ∑ j, c j * pull33 (S.form sf (h:=h) ⟨i,j⟩) z := by
    by_cases hi : i ∈ t
    · obtain ⟨c,q⟩ := S.pieceExpansion sf g (w i hi)
      exact ⟨c,fun _ => q⟩
    exact ⟨0,fun a => (hi a).elim⟩
  choose c hc using aux
  let T : Finset (S.I n h) := t.sigma (fun _ => Finset.univ)
  let y : S.I n h → ℂ := fun j => c j.1 j.2
  let v := Function.extend S.code y (fun _ => 0)
  refine ⟨T.image S.code,v,?_,?_⟩
  · intro m hm
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hm
    exact (S.rights C sf i k).mpr (w i.1 (Finset.mem_sigma.mp hi).1)
  have e (z : ℍ) :
      pull33 (combo33 (T.image S.code) v (S.seeds C n h).F) z =
      ∑ i ∈ t, pull33 ((S.block n h i).φ ((S.block n h i).coeff G)) z := by
    change (∑ j ∈ T.image S.code, v j * pull33 ((S.seeds C n h).F j) z) = _
    rw [Finset.sum_image S.inj.injOn,Finset.sum_sigma]
    apply sum_congr rfl
    intro i hi
    rw [hc i hi z]
    apply sum_congr rfl
    intro j _
    rw [S.fcode C sf]
    have u : v (S.code (n:=n) (h:=h) ⟨i,j⟩) = c i j := S.inj.extend_apply y _ _
    rw [u]
  simp_rw [e]
  exact lt

theorem fresh : Fresh33 (S.seeds C) U where
  prim := by
    intro n sf h k j v
    obtain ⟨i,rfl,u⟩ := S.listed C v
    rw [S.fcode C sf]
    exact ((S.block n h i.1).fitNew S.maass u _).mp
      ((S.block n h i.1).isNew S.a sf (S.vec sf i))
  norm := by
    intro n sf h j v
    obtain ⟨_,i,rfl⟩ := (show S.live n h j from v.1)
    rw [S.fcode C sf]
    exact S.norm sf i
  approx := by
    intro n sf h k G g ε he
    exact S.approximation C sf g ε he
end Spectrum34

end Spec

end Estimate
end MX19
