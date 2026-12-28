import Kernel44
import Mathlib.Data.Nat.Factorization.Induction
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
structure Mult44 (a : ℕ → ℂ) : Prop where
  one : a 1 = 1
  mul : ∀ {m n : ℕ}, m.Coprime n → a (m*n) = a m * a n

variable {a b c : ℕ → ℂ}
theorem distribute44 (z : a 0 = 0) (u : Mult44 a) (v : Mult44 b) (w : Mult44 c)
    (h : ∀ (p m : ℕ), p.Prime → 0 < m →
       ‖a (p^m)‖ ≤ ‖b (p^m)‖ ∨ ‖a (p^m)‖ ≤ ‖c (p^m)‖) (k : ℕ) :
    ∃ x : ℕ × ℕ, x.1*x.2 = k ∧ ‖a k‖ ≤ ‖b x.1‖ * ‖c x.2‖ := by
  induction k using Nat.recOnPosPrimePosCoprime with
  | zero => exact ⟨(0,1),by simp [z,w.one]⟩
  | one => exact ⟨(1,1),by simp [u.one,v.one,w.one]⟩
  | prime_pow p m hp hm =>
    rcases h p m hp hm with t|t
    · exact ⟨(p^m,1),by simp [w.one,t]⟩
    · exact ⟨(1,p^m),by simp [v.one,t]⟩
  | coprime i j _ _ hij hi hj =>
    obtain ⟨⟨r,s⟩,rfl,h₁⟩ := hi
    obtain ⟨⟨t,l⟩,rfl,h₂⟩ := hj
    change Nat.Coprime (r*s) (t*l) at hij
    have rt := (hij.of_dvd_left (dvd_mul_right r s)).of_dvd_right (dvd_mul_right t l)
    have sl := (hij.of_dvd_left (dvd_mul_left s r)).of_dvd_right (dvd_mul_left l t)
    refine ⟨(r*t,s*l),by exact mul_mul_mul_comm _ _ _ _,?_⟩
    change ‖a (r*s*(t*l))‖ ≤ ‖b (r*t)‖ * ‖c (s*l)‖
    rw [u.mul hij,v.mul rt,w.mul sl,norm_mul,norm_mul,norm_mul,mul_mul_mul_comm]
    exact mul_le_mul h₁ h₂ (norm_nonneg _) (by positivity)

theorem compare44 (z : a 0 = 0) (u : Mult44 a) (v : Mult44 b) (w : Mult44 c)
    (hb : absolute44 b) (hc : absolute44 c)
    (h : ∀ (p m : ℕ), p.Prime → 0 < m →
      ‖a (p^m)‖ ≤ ‖b (p^m)‖ ∨ ‖a (p^m)‖ ≤ ‖c (p^m)‖) : absolute44 a := by
  intro σ hs
  choose f eq le using distribute44 z u v w h
  have inj : Function.Injective f := fun i j e => (eq i).symm.trans (by rw [e,eq])
  have s := (hb σ hs).mul_of_nonneg (hc σ hs) (fun n => by dsimp; positivity)
    (fun n => by dsimp; positivity)
  apply Summable.of_nonneg_of_le (fun n => by positivity) _ (s.comp_injective inj)
  intro n
  simp only [Function.comp_apply,div_mul_div_comm]
  have e : (n:ℝ)^σ = ((f n).1:ℝ)^σ * ((f n).2:ℝ)^σ := by
    rw [← Real.mul_rpow (by positivity) (by positivity),← Nat.cast_mul,eq]
  rw [e]
  exact div_le_div_of_nonneg_right (le n) (by positivity)

end Spec
end Estimate
end MX19
