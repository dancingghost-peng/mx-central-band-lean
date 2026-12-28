import Core80
import Derivative51
open Finset Filter
noncomputable section
namespace MX80
open MX Real MX79
open ArithmeticFunction
open MX53 (tau tn)
open MX76 (U Env slack76 environs)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
variable {H X M N m n p q r g t a b l u i j d : ℕ}
variable {P Q S : Finset ℕ} {G A B : ℝ} {c f : ℕ → ℝ}

open MeasureTheory MX19 MX19.Estimate.Spec MX18
theorem complex_jet (H : ℕ) (hm : 0<M) (k : ℕ) :
    iteratedDeriv k (MX79.test H M hm).f =
      fun x => Complex.ofReal (iteratedDeriv k (win H M) x) := by
  induction k with
  | zero => simp [MX79.test]
  | succ k ih =>
    rw [iteratedDeriv_succ,ih,iteratedDeriv_succ]
    funext x
    have h := (win_smooth H M).differentiable_iteratedDeriv k (by exact WithTop.coe_lt_coe.mpr (WithTop.coe_lt_top k)) x
    exact h.hasDerivAt.ofReal_comp.deriv

theorem diff_iter (p : Test) (k : ℕ) : ((Test.diff^[k]) p).f = iteratedDeriv k p.f := by
  induction k with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply',iteratedDeriv_succ,←ih]
    rfl

theorem mass_bound (k : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {H M : ℕ}, MX53.Room H → ∀ hm : 0<M,
      derivMass (MX79.test H M hm) k ≤ 2*M*((logScale H^20/M)^k*C) := by
  obtain ⟨C,hc,h⟩ := derivative_bound k
  refine ⟨C,hc,?_⟩
  intro H M hr hm
  let p := MX79.test H M hm
  have hs : tsupport p.f ⊆ Set.Icc 0 (2*(M:ℝ)) := by
    apply closure_minimal _ isClosed_Icc
    intro x hx
    have ha : win H M x ≠ 0 := fun ha => hx (by simp [p,MX79.test,ha])
    have hb : (0:ℝ)<M := by positivity
    exact ⟨le_of_not_gt fun h => ha (outside hm (.inl h.le)),
      le_of_not_gt fun h => ha (outside hm (.inr (by linarith)))⟩
  have he : ((Test.diff^[k]) p).f = iteratedDeriv k p.f := diff_iter p k
  change derivMass p k ≤ _
  rw [derivMass,he,←setIntegral_eq_integral_of_forall_compl_eq_zero (s:=Set.Icc 0 (2*M:ℝ))
    (by intro y hy; rw [image_eq_zero_of_notMem_tsupport (fun he => hy (hs (dsupp p k he))),norm_zero])]
  have hh : ∀ y ∈ Set.Icc (0:ℝ) (2*M), ‖‖iteratedDeriv k p.f y‖‖ ≤ (logScale H^20/M)^k*C := by
    intro y _
    rw [norm_norm,complex_jet,Complex.norm_real,Real.norm_eq_abs]
    exact h hr hm _
  apply (le_abs_self _).trans
  rw [←Real.norm_eq_abs]
  apply (norm_setIntegral_le_of_norm_le_const isCompact_Icc.measure_lt_top hh).trans
  rw [Real.volume_real_Icc,sub_zero,max_eq_left (by positivity)]
  exact le_of_eq (by ring)

end MX80

