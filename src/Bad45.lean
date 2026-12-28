import Hyper45
import Mathlib.Data.Nat.Pairing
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
open DirichletCharacter
variable {N b l d : ℕ}

/-- Monomials in fixed finite local factors. A nonzero rational is recorded
by its positive real size and by its residue (zero is allowed at a denominator). -/
structure Expansion45 where
  c : ℕ → ℂ
  s : ℕ → ℝ
  residue : ∀ q : ℕ, ℕ → ZMod q

def Expansion45.times (B D : Expansion45) : Expansion45 where
  c i := B.c (Nat.unpair i).1 * D.c (Nat.unpair i).2
  s i := B.s (Nat.unpair i).1 * D.s (Nat.unpair i).2
  residue q i := B.residue q (Nat.unpair i).1 * D.residue q (Nat.unpair i).2

inductive Fixed45 : Expansion45 → Prop
  | poly (B : Expansion45) (L : ℕ) (h : ∀ i, L ≤ i → B.c i = 0)
      (bound : ∃ T : ℝ, 0 < T ∧ ∀ i, 0 ≤ B.s i ∧ B.s i ≤ T) : Fixed45 B
  | inverse (p : ℕ) (hp : p.Prime) (z : ℂ) (hz : ‖z‖ < 1) :
      Fixed45 ⟨fun i => z^i,fun i => ((p:ℝ)^i)⁻¹,fun q i => ((p:ZMod q)^i)⁻¹⟩
  | times {B D} : Fixed45 B → Fixed45 D → Fixed45 (B.times D)

theorem Fixed45.abs {B : Expansion45} (s : Fixed45 B) : Summable fun i => ‖B.c i‖ := by
  induction s with
  | poly B L h _ =>
    apply summable_of_ne_finset_zero (s:=Finset.range L)
    intro i e
    rw [h i (le_of_not_gt (mt Finset.mem_range.mpr e)),norm_zero]
  | inverse p hp z hz =>
    simp only [norm_pow]
    exact summable_geometric_of_lt_one (norm_nonneg _) hz
  | @times U V _ _ h k =>
    have t := h.mul_of_nonneg k (fun i => norm_nonneg _) (fun i => norm_nonneg _)
    simp only [Expansion45.times,norm_mul]
    exact t.comp_injective (i:=Nat.unpair) Nat.pairEquiv.symm.injective

theorem Fixed45.range {B : Expansion45} (s : Fixed45 B) :
    ∃ T : ℝ, 0 < T ∧ ∀ i, 0 ≤ B.s i ∧ B.s i ≤ T := by
  induction s with
  | poly _ _ _ b => exact b
  | inverse p hp z hz =>
    refine ⟨1,one_pos,fun i => ⟨by dsimp;positivity,?_⟩⟩
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (by exact_mod_cast hp.one_le))
  | times _ _ h k =>
    obtain ⟨A,a,v⟩ := h
    obtain ⟨D,d,w⟩ := k
    exact ⟨A*D,by positivity,fun i =>
      ⟨mul_nonneg (v _).1 (w _).1,mul_le_mul (v _).2 (w _).2 (w _).1 a.le⟩⟩

theorem Fixed45.moment {B : Expansion45} (s : Fixed45 B) {σ : ℝ} (u : 0 < σ) :
    Summable fun i => ‖B.c i‖ * B.s i ^ σ := by
  obtain ⟨T,_,v⟩ := s.range
  exact Summable.of_nonneg_of_le (fun i => mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (v i).1 _))
    (fun i => mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (v i).1 (v i).2 u.le) (norm_nonneg _))
    (s.abs.mul_right (T^σ))

end Spec
end Estimate
end MX19
