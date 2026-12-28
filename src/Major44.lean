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
def full44 (J : Finset (Fin 5)) (s : Slots44) (i : Index41) : ℂ :=
  if i.1 ∈ J ∧ i.2 ∈ J then s i.1 * star (s i.2) else 0
def rs44 (J : Finset (Fin 5)) (s : Slots44) (m : ℕ) :=
  ∑ u ∈ shell41 m, ∏ i, (full44 J s i)^(u i).val

theorem temp44 (J : Finset (Fin 5)) (s : Slots44) (h : ∀ i, ‖s i‖ ≤ 1) (m : ℕ) :
    ‖power44 J s m‖ ≤ ((shell41 m).card : ℝ) := by
  refine (norm_sum_le _ _).trans ?_
  have r (i : Index41) : ‖tensor44 J s i‖ ≤ 1 := by
    unfold tensor44
    split
    · rw [norm_mul]
      exact mul_le_one₀ (h _) (norm_nonneg _) (h _)
    simp
  calc
    _ ≤ ∑ _ ∈ shell41 m, (1:ℝ) := by
      refine sum_le_sum fun u _ => ?_
      rw [norm_prod]
      exact prod_le_one (fun _ _ => norm_nonneg _) (fun i _ => by
        rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (r i))
    _ = _ := by simp

theorem large44 (J : Finset (Fin 5)) (s : Slots44)
    (h : ∀ i, (‖s i‖:ℂ) = s i) (m : ℕ) : ‖power44 J s m‖ ≤ ‖rs44 J s m‖ := by
  have t (i : Index41) : ‖tensor44 J s i‖ ≤ ‖full44 J s i‖ := by
    unfold tensor44
    split
    · rename_i a
      simp [full44,a.1,a.2.1]
    rw [norm_zero];exact norm_nonneg _
  have g (i : Index41) : (‖full44 J s i‖:ℂ) = full44 J s i := by
    have z (j : Fin 5) : star (s j) = s j := by
      rw [← h j,Complex.star_def,Complex.conj_ofReal]
    unfold full44
    split <;> simp [z,h]
  let b := fun u : Index41 → Fin (m+1) => ∏ i, ‖full44 J s i‖^(u i).val
  have l : rs44 J s m = ((∑ u ∈ shell41 m, b u:ℝ):ℂ) := by
    simp only [rs44,b,Complex.ofReal_sum,Complex.ofReal_prod,Complex.ofReal_pow,g]
  have y : 0 ≤ ∑ u ∈ shell41 m, b u := sum_nonneg fun _ _ => prod_nonneg fun _ _ => by positivity
  rw [l,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg y]
  refine (norm_sum_le _ _).trans (sum_le_sum fun u _ => ?_)
  rw [norm_prod]
  exact prod_le_prod (fun i _ => norm_nonneg _) (fun i _ => by
    rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (t i) _)

theorem positive44 {z w : ℂ} (iz : z.im = 0) (iw : w.im = 0) (m : z*w=1) :
    ∀ i, (‖fourth44 z w i‖:ℂ) = fourth44 z w i := by
  have a : (z.re:ℂ) = z := by rw [← Complex.re_add_im z]; simp [iz]
  have b : (w.re:ℂ) = w := by rw [← Complex.re_add_im w]; simp [iw]
  have l : z.re * w.re = 1 := by exact_mod_cast (show (z.re:ℂ)*w.re = 1 by rw [a,b,m])
  have nz : z.re ≠ 0 := left_ne_zero_of_mul_eq_one l
  have e : w.re = z.re⁻¹ := eq_inv_of_mul_eq_one_left ((mul_comm _ _).trans l)
  intro i
  have p : 0 ≤ fourth41 z.re i := by unfold fourth41; positivity
  have q : fourth44 z w i = (fourth41 z.re i:ℂ) := by
    rw [fourth_eq41 _ nz,← e]
    simp only [fourth44,Complex.ofReal_mul,Complex.ofReal_pow,a,b]
  rw [q,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg p]

theorem major44 (J : Finset (Fin 5)) (m : ℕ) {z w : ℂ} {l : ℝ}
    (e : z+w = l) (r : z*w = 1) :
    ‖power44 J (fourth44 z w) m‖ ≤ ((shell41 m).card : ℝ) ∨
    ‖power44 J (fourth44 z w) m‖ ≤ ‖rs44 J (fourth44 z w) m‖ := by
  by_cases h : ‖z‖ ≤ 1 ∧ ‖w‖ ≤ 1
  · left
    apply temp44
    intro i
    rw [fourth44,norm_mul,norm_pow,norm_pow]
    exact mul_le_one₀ (pow_le_one₀ (norm_nonneg _) h.1) (by positivity)
      (pow_le_one₀ (norm_nonneg _) h.2)
  right
  have t : z.im = 0 ∧ w.im = 0 := by
    by_cases u : ‖z‖ ≤ 1
    · exact (realLarge41 ((add_comm _ _).trans e) ((mul_comm _ _).trans r)
        (lt_of_not_ge (fun a => h ⟨u,a⟩))).symm
    exact realLarge41 e r (lt_of_not_ge u)
  exact large44 J _ (positive44 t.1 t.2 r) m

end Spec
end Estimate
end MX19
