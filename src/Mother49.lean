import Window48
open Finset Filter
noncomputable section
namespace MX49
open MX MX19 MX18 MX48
open scoped Classical ContDiff
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000

open Real
def translate (p : Test) (c : ℝ) : Test where
  f x := p.f (x-c)
  sm := p.sm.comp (contDiff_id.sub contDiff_const)
  cp := p.cp.comp_homeomorph (Homeomorph.subRight c)

def one : MX48.Scale := ⟨1,by decide⟩
theorem scale_bump (s : MX48.Scale) (x : ℝ) :
    s.bump x = one.bump (x/s.n) := by
  have hs := s.pos
  rw [ContDiffBump.apply,ContDiffBump.apply]
  simp only [MX48.Scale.bump,one,Nat.cast_one,smul_eq_mul]
  congr 1 <;> field_simp

def mother : Test where
  f x := one.test.f (exp x)
  sm := one.test.sm.comp contDiff_exp
  cp := by
    refine exists_compact_iff_hasCompactSupport.mp
      ⟨Set.Icc (log (1/2)) (log 5),isCompact_Icc,?_⟩
    intro x hx
    change ((one.bump (exp x)):ℂ) = 0
    apply Complex.ofReal_eq_zero.mpr
    apply MX48.Scale.vanishes
    simp only [one,Nat.cast_one,Set.mem_Icc,not_and] at *
    by_cases ha : log (1/2) ≤ x
    · right
      have := exp_lt_exp.mpr (lt_of_not_ge (hx ha))
      rw [exp_log (by norm_num)] at this
      linarith
    · left
      have := exp_lt_exp.mpr (lt_of_not_ge ha)
      rw [exp_log (by norm_num)] at this
      linarith

def phi (k : MX48.Scale) (P : ℕ) := translate mother (log ((k.n:ℝ)*P))
theorem phi_value (k : MX48.Scale) {P l : ℕ} (hp : 0 < P) (hl : 0 < l) :
    (phi k P).f (log (l*P:ℕ)) = (k.val l:ℂ) := by
  have hk := k.pos
  change ((one.bump (exp (log (l*P:ℕ) - log ((k.n:ℝ)*P)))):ℂ) = ((k.bump l):ℂ)
  rw [exp_sub,exp_log (by positivity),exp_log (by positivity),scale_bump k,Nat.cast_mul,
    mul_div_mul_right _ _ (by positivity : (P:ℝ) ≠ 0)]
theorem phi_out (k : MX48.Scale) {P l : ℕ} (hp : 0 < P) (he : l ∉ k.span)
    (hl : 0 < l) : (phi k P).f (log (l*P:ℕ)) = 0 := by
  rw [phi_value k hp hl]
  apply Complex.ofReal_eq_zero.mpr
  apply MX48.Scale.vanishes
  rw [MX48.Scale.span,mem_Icc] at he
  exact_mod_cast (show 2*l ≤ k.n ∨ 5*k.n < l by omega)
theorem phi_bounds (k : MX48.Scale) (P : ℕ) {c : ℕ} (hc : 0 < c)
    (hp : 0 < P) (he : (phi k P).f (log c) ≠ 0) :
    k.n*(P:ℝ) ≤ 2*c ∧ (c:ℝ) ≤ 5*(k.n*P:ℝ) := by
  have hk := k.pos
  change ((one.bump (exp (log c-log ((k.n:ℝ)*P)))):ℂ) ≠ 0 at he
  rw [exp_sub,exp_log (by positivity),exp_log (by positivity)] at he
  have hn : ¬ (2*((c:ℝ)/(k.n*P)) ≤ 1 ∨ 5 < (c:ℝ)/(k.n*P)) := by
    intro hu
    apply he
    apply Complex.ofReal_eq_zero.mpr
    apply MX48.Scale.vanishes
    simpa [one] using hu
  push Not at hn
  rw [← mul_div_assoc,lt_div_iff₀ (by positivity),one_mul] at hn
  exact ⟨hn.1.le,(div_le_iff₀ (by positivity)).mp hn.2⟩
end MX49
