import MellinData
import Moment
open MeasureTheory Real FourierTransform Filter
open scoped FourierTransform SchwartzMap Topology ContDiff Interval
noncomputable section
namespace MX18
set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {H : ℝ → ℂ} {m : ℂ → ℂ} {C : ℝ}

variable {level : ℕ}

theorem entry_decay (h : MellinData H m C) (i j : ℕ) (u : UnitIndex level) :
    ‖geometric H i j u‖ ≤
      (Real.exp (7/2*(Real.log i+Real.log j))*(∫ t, ‖row m height t‖)) / (u.c:ℝ)^8 := by
  have hc : 0 < (u.c:ℝ) := by exact_mod_cast u.hc
  let x := Real.log i+Real.log j-2*Real.log u.c
  have he : Real.exp (7/2*x) = Real.exp (7/2*(Real.log i+Real.log j))/(u.c:ℝ)^7 := by
    have h1 : 7/2*x = 7/2*(Real.log i+Real.log j)-((7:ℕ):ℝ)*Real.log u.c := by
      unfold x; push_cast; ring
    rw [h1,Real.exp_sub,Real.exp_nat_mul,Real.exp_log hc]
  have hv : ‖𝓕 (row m height) x‖ ≤ ∫ t, ‖row m height t‖ := by
    rw [Real.fourier_real_eq]
    apply (norm_integral_le_integral_norm _).trans
    simp only [Circle.smul_def,smul_eq_mul,norm_mul,Circle.norm_coe,one_mul,le_refl]
  unfold geometric
  rw [norm_div,norm_mul,norm_mul,Circle.norm_coe,Circle.norm_coe,one_mul,one_mul,
    Complex.norm_natCast,h.invert x,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _),he]
  apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hv (by positivity :
    0 ≤ Real.exp (7/2*(Real.log i+Real.log j))/(u.c:ℝ)^7)) hc.le).trans
  exact le_of_eq (by field_simp)

/-- The series over (c,z) in the pointwise trace converges absolutely,
even before inserting the smooth short axes and doing Poisson. -/
theorem entry_summable (h : MellinData H m C) (level i j : ℕ) :
    Summable (fun u : UnitIndex level => geometric H i j u) := by
  let A := Real.exp (7/2*(Real.log i+Real.log j))*(∫ t, ‖row m height t‖)
  have hA : 0 ≤ A := by unfold A; positivity
  let f := fun n : ℕ => 1/(n:ℝ)^2
  have hf : Summable f := Real.summable_one_div_nat_pow.mpr (by decide)
  have hn : 0 ≤ f := by intro n; dsimp [f]; positivity
  let k := fun u : UnitIndex level => (u.c, u.z.toNat+1)
  have hk : Function.Injective k := by
    intro u v he
    have h1 := u.low
    have h2 := v.low
    simp only [k,Prod.mk.injEq] at he
    exact UnitIndex.ext he.1 (by omega)
  have hc := ((hf.mul_of_nonneg hf hn hn).comp_injective hk).mul_left A
  apply Summable.of_norm
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_ hc
  intro u
  apply (entry_decay h i j u).trans
  have hh := u.high
  have hl := u.low
  have hm : (u.z.toNat:ℝ)+1 ≤ u.c := by exact_mod_cast (show u.z.toNat+1 ≤ u.c by omega)
  have hu : 1 ≤ (u.c:ℝ) := by exact_mod_cast u.hc
  have hp : 0 < (u.c:ℝ) := by linarith
  have ht : (u.c:ℝ)^2*((u.z.toNat:ℝ)+1)^2 ≤ (u.c:ℝ)^8 := by
    calc
      _ ≤ (u.c:ℝ)^2*(u.c:ℝ)^2 := by gcongr
      _ = (u.c:ℝ)^4 := by ring
      _ ≤ _ := pow_le_pow_right₀ hu (by decide)
  change A / (u.c:ℝ)^8 ≤ A*(f _ * f _)
  simp only [f,k,Nat.cast_add,Nat.cast_one,← mul_div_assoc,mul_one]
  apply (div_le_div_of_nonneg_left hA (by positivity) ht).trans
  exact le_of_eq (by field_simp)

def sumEntry (level : ℕ) (H : ℝ → ℂ) (i j : ℕ) :=
  ∑' u : UnitIndex level, geometric H i j u

/-- (3.14) on individual indices, with the omitted spectrum positive. -/
structure FullTrace (level : ℕ) (H : ℝ → ℂ) (I : Finset ℕ) (w : ℕ → ℝ)
    (eig : ℕ → ℕ → ℝ) (B : ℝ) where
  rest : ℕ → ℕ → ℝ
  trace : ∀ i j, 0 < i → 0 < j →
    ((gram I w eig i j + rest i j:ℝ):ℂ) =
      ((if i = j then B else 0:ℝ):ℂ) + sumEntry level H i j
  positive : ∀ s : Finset ℕ, (∀ n ∈ s, 0 < n) → ∀ c, 0 ≤ form s c rest

variable {I : Finset ℕ} {w : ℕ → ℝ} {eig : ℕ → ℕ → ℝ} {B : ℝ}

def realEntry (level : ℕ) (H : ℝ → ℂ) (i j : ℕ) := (sumEntry level H i j).re

def FullTrace.tr (h : FullTrace level H I w eig B) :
    TraceIdentity I w eig B (realEntry level H) where
  rest := h.rest
  trace := by
    intro i j hi hj
    simpa only [Complex.ofReal_re,Complex.add_re,realEntry] using
      congrArg Complex.re (h.trace i j hi hj)
  positive := h.positive

theorem FullTrace.entries (h : FullTrace level H I w eig B) (g : MellinData H m C) :
    KloostermanEntries level H (realEntry level H) := by
  intro i j hi hj
  have he : (realEntry level H i j:ℂ) = sumEntry level H i j := by
    have hv := congrArg Complex.ofReal (h.tr.trace i j hi hj)
    simp only [FullTrace.tr] at hv
    rw [h.trace i j hi hj,Complex.ofReal_add] at hv
    exact (add_left_cancel hv).symm
  rw [he]
  exact (entry_summable g level i j).hasSum
end MX18
