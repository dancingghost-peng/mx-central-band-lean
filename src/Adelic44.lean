import Sym44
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
/-- One GL(2) representation at a fixed conductor and trivial central character.
The local pair is unordered, with no norm input on either coordinate. -/
structure GLtwo44 where
  Rep : ℕ → Type
  alpha : ∀ {n : ℕ}, Rep n → ℕ → ℂ
  beta : ∀ {n : ℕ}, Rep n → ℕ → ℂ
  det : ∀ {n p : ℕ} (r : Rep n), p.Prime → ¬ p ∣ n → alpha r p * beta r p = 1
  correspond : ∀ {n k : ℕ} {F : Field31} {L : ℕ → ℝ} {lam : ℝ},
    Squarefree n → Eigenline44 n false k F L → Eigen37 lam (pull33 F) →
    (∃ o : Bool, ∀ u y, 0 < y → F (-u) y = (if o then -1 else 1) * F u y) →
    ∃ r : Rep n, ∀ p [Fact p.Prime], ¬ p ∣ n → ∀ z : ℍ,
      action33 p F z = (Real.sqrt p:ℂ) * (alpha r p + beta r p) * pull33 F z

def Transfer44 (G : GLtwo44) (C : Catalog44) :=
  ∀ {n}, Squarefree n → ∀ r : G.Rep n,
    ∃ (d : ℕ) (parts : Fin d → C.Label),
    (∀ j {p m : ℕ}, p.Prime → p ∣ n → 0 < m → C.coeff (parts j) (p^m) = 0) ∧
    ∀ {p : ℕ}, p.Prime → ¬ p ∣ n → ∀ z w : ℂ,
      ((z = G.alpha r p ∧ w = G.beta r p) ∨ (w = G.alpha r p ∧ z = G.beta r p)) →
      ∃ u : Fin 5 → Fin d, Function.Surjective u ∧
        ∀ j, C.atPlace (parts j) p (fibre44 u j) (fourth44 z w)

theorem samePair44 {a b z w : ℂ} (e : z+w = a+b) (t : z*w = a*b) :
    (z = a ∧ w = b) ∨ (w = a ∧ z = b) := by
  have u : (z-a)*(z-b) = 0 := by linear_combination z*e - t
  rcases mul_eq_zero.mp u with h|h
  · left
    rw [sub_eq_zero.mp h] at e
    exact ⟨sub_eq_zero.mp h,add_left_cancel e⟩
  right
  rw [sub_eq_zero.mp h,add_comm b] at e
  exact ⟨add_right_cancel e,sub_eq_zero.mp h⟩

theorem Eigenline44.spherical {L : ℕ → ℝ} (s : Eigenline44 n false k F L)
    [hp : Fact p.Prime] (v : ¬ p ∣ n) (a : ℂ)
    (q : ∀ z : ℍ, action33 p F z = (Real.sqrt p:ℂ)*a*pull33 F z) :
    (L p:ℂ) = a := by
  obtain ⟨z,hz⟩ : ∃ z, pull33 F z ≠ 0 := by
    by_contra! h
    exact s.nonzero (funext h)
  have f := (s.good p (hp.out.coprime_iff_not_dvd.mpr v).symm z).symm.trans (q z)
  rw [Complex.ofReal_mul] at f
  have b : (Real.sqrt p:ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 (by exact_mod_cast hp.out.pos)).ne'
  exact mul_left_cancel₀ b (mul_right_cancel₀ hz f)

theorem GLtwo44.kim {C : Catalog44} (G : GLtwo44) (u : Transfer44 G C) : Kim44 C := by
  intro n k F L lam sf line eig sign
  obtain ⟨r,h⟩ := G.correspond sf line eig sign
  obtain ⟨d,parts,bad,v⟩ := u sf r
  refine ⟨d,parts,bad,?_⟩
  intro p hp np z w e t
  let : Fact p.Prime := ⟨hp⟩
  exact v hp np z w (samePair44 (e.trans (line.spherical np _ (h p np)))
    (t.trans (G.det r hp np).symm))

end Spec
end Estimate
end MX19
