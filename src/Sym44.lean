import Frob44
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
abbrev Slots44 := Fin 5 → ℂ
def fourth44 (z w : ℂ) : Slots44 := fun i => z^(4-i.val)*w^i.val
def tensor44 (J : Finset (Fin 5)) (s : Slots44) (i : Index41) :=
  if i.1 ∈ J ∧ i.2 ∈ J ∧ i.1 ≤ i.2 then s i.1 * s i.2 else 0
def power44 (J : Finset (Fin 5)) (s : Slots44) (m : ℕ) :=
  ∑ u ∈ shell41 m, ∏ i, (tensor44 J s i)^(u i).val

theorem tensorEq44 (J : Finset (Fin 5)) {x : ℝ} (hx : x ≠ 0) (i : Index41) :
    tensor44 J (fourth44 x ((x⁻¹:ℝ):ℂ)) i = (weight41 J x i:ℂ) := by
  unfold tensor44 weight41 fourth44
  rw [fourth_eq41 x hx,fourth_eq41 x hx]
  split <;> push_cast <;> rfl

theorem powerEq44 (J : Finset (Fin 5)) {x : ℝ} (hx : x ≠ 0) (m : ℕ) :
    power44 J (fourth44 x ((x⁻¹:ℝ):ℂ)) m = (local41 J x m:ℂ) := by
  simp only [power44,local41,Complex.ofReal_sum,Complex.ofReal_prod,Complex.ofReal_pow,
    tensorEq44 J hx]

/-- An abstract catalogue of unitary cuspidal components, with local
coordinates indexed by subsets of the five slots, in arbitrary order. -/
structure Catalog44 where
  Label : Type
  rank : Label → ℕ
  atPlace : Label → ℕ → Finset (Fin 5) → Slots44 → Prop
  size : ∀ {rep p J s}, atPlace rep p J s → J.card = rank rep
  unitary : ∀ {rep p J s}, atPlace rep p J s → rank rep = 1 → ∀ i ∈ J, ‖s i‖ = 1
  coeff : Label → ℕ → ℂ
  zero : ∀ rep, coeff rep 0 = 0
  euler : ∀ {rep p J s}, p.Prime → atPlace rep p J s → ∀ m, coeff rep (p^m) = power44 J s m

def fibre44 {d : ℕ} (u : Fin 5 → Fin d) (j : Fin d) :=
  Finset.univ.filter fun i => u i = j

/-- One global isobaric decomposition per form. A permutation of local slots
may change with the prime and with the ordering of the GL(2) roots. -/
structure Fourth44 (C : Catalog44) (n : ℕ) (L : ℕ → ℝ) where
  d : ℕ
  parts : Fin d → C.Label
  bad : ∀ j {p m : ℕ}, p.Prime → p ∣ n → 0 < m → C.coeff (parts j) (p^m) = 0
  places : ∀ {p : ℕ}, p.Prime → ¬ p ∣ n → ∀ z w : ℂ, z+w = L p → z*w = 1 →
    ∃ u : Fin 5 → Fin d, Function.Surjective u ∧
      ∀ j, C.atPlace (parts j) p (fibre44 u j) (fourth44 z w)

def Kim44 (C : Catalog44) :=
  ∀ {n k : ℕ} {F : Field31} {L : ℕ → ℝ} {lam : ℝ},
    Squarefree n → Eigenline44 n false k F L → Eigen37 lam (pull33 F) →
    (∃ o : Bool, ∀ u y, 0 < y → F (-u) y = (if o then -1 else 1) * F u y) →
    Nonempty (Fourth44 C n L)

theorem Source41.transfer44 {C : Catalog44} {ν : ℝ} {L : ℕ → ℝ}
    (s : Source41 n false k ν F L) (sf : Squarefree n) (K : Kim44 C) :
    Nonempty (Fourth44 C n L) := K sf s.line44 (s.laplace rfl) (s.parity rfl)

theorem Fourth44.select {C : Catalog44} {L : ℕ → ℝ} (B : Fourth44 C n L)
    (hp : p.Prime) (v : ¬ p ∣ n) {x : ℝ} (gt : 1 < |x|) (e : x+x⁻¹ = L p) :
    ∃ (j : Fin B.d) (J : Finset (Fin 5)), 0 ∈ J ∧ 2 ≤ J.card ∧
      C.atPlace (B.parts j) p J (fourth44 x ((x⁻¹:ℝ):ℂ)) := by
  have hx : x ≠ 0 := by intro h; norm_num [h] at gt
  obtain ⟨u,_,w⟩ := B.places hp v x ((x⁻¹:ℝ):ℂ) (by exact_mod_cast e)
    (by exact_mod_cast mul_inv_cancel₀ hx)
  let J := fibre44 u (u 0)
  have h : (0 : Fin 5) ∈ J := by simp [J,fibre44]
  refine ⟨u 0,J,h,?_,w _⟩
  have a : 0 < J.card := Finset.card_pos.mpr ⟨0,h⟩
  by_contra! t
  have b : C.rank (B.parts (u 0)) = 1 := (C.size (w (u 0))).symm.trans
    (show J.card = 1 by omega)
  have m := C.unitary (w _) b _ h
  simp [fourth44,norm_pow,Complex.norm_real,Real.norm_eq_abs] at m
  exact (one_lt_pow₀ gt (by decide : (4:ℕ) ≠ 0)).ne' m

end Spec
end Estimate
end MX19
