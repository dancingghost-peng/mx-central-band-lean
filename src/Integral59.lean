import Sheet59
open Finset Filter
noncomputable section
namespace MX59
open MX MX18 MX19 MX19.Estimate MX19.Estimate.Spec MX58
open scoped FourierTransform ContDiff Classical SchwartzMap
open Real MeasureTheory FourierTransform
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 18000

open MX49
variable {H : ℕ} {δ Y L : ℝ}

def orientTest (neg : Bool) (p : Test) := if neg then p.dual else p
def reflection (neg : Bool) (p : Ax) (y t ξ : ℝ) :=
  MX49.orient neg (p.weight y t) * char25 (-(t*ξ))

theorem integrable_ref (neg : Bool) (p : Ax) (y ξ : ℝ) :
    Integrable (fun t => reflection neg p y t ξ) := by
  let g := orientTest neg (p.test y)
  have he : (fun t => reflection neg p y t ξ) = fun t => g.f t * char25 (-(t*ξ)) := by
    funext t
    cases neg <;> rfl
  rw [he]
  apply Continuous.integrable_of_hasCompactSupport _ (g.cp.mul_right (f':=fun t => char25 (-(t*ξ))))
  apply g.sm.continuous.mul
  simp only [char25,fourierChar_apply]
  fun_prop

theorem reflect_eq (neg : Bool) (p : Ax) (y ξ : ℝ) :
    𝓕 (orientTest neg (p.test y)).f ξ =
    ∫ t in Set.Icc (0:ℝ) 5, reflection neg p y t ξ := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (by
    intro t ht; simp [reflection,p.zero y t ht,MX49.orient]),Real.fourier_real_eq]
  apply integral_congr_ae
  filter_upwards with t
  rw [Circle.smul_def,smul_eq_mul,mul_comm]
  cases neg <;> rfl

variable (r : Box H δ)
def Box.scale (r : Box H δ) := (r.K.n:ℝ)*r.P
theorem Box.sp (r : Box H δ) : 0 < r.scale := by
  have := r.K.pos
  have := r.size.toLevel.pp
  unfold Box.scale; positivity

def Box.transformed (r : Box H δ) (neg : Bool) (p : Pair → Ax) (Y : ℝ)
    (x : Pair) (l c : ℕ) :=
  𝓕 (orientTest neg ((p x).test (c/r.scale))).f (Y*l/c)
def Box.reflect (r : Box H δ) (neg : Bool) (p : Pair → Ax) (Y t : ℝ)
    (x : Pair) (l c : ℕ) :=
  reflection neg (p x) (c/r.scale) t (Y*l/c)

theorem invert (neg : Bool) (p : Pair → Ax) (u : ℕ → ℂ) (Y : ℝ) :
    r.val u (r.transformed neg p Y) =
    ∫ t in Set.Icc (0:ℝ) 5, r.val u (r.reflect neg p Y t) := by
  let g := fun x l c => entry r.W r.B r.A r.sg u (phi r.K r.P) (label r.a r.b r.j r.U x) l c
  have hi (x : Pair) (l c : ℕ) := ((integrable_ref neg (p x) (c/r.scale)
    ((Y:ℝ)*l/c)).const_mul (g x l c)).integrableOn (s:=Set.Icc (0:ℝ) 5)
  unfold Box.val integralBox Box.reflect
  rw [integral_finsetSum _ (fun x _ => integrable_finsetSum _ (fun l _ =>
    integrable_finsetSum _ (fun c _ => hi x l c)))]
  apply sum_congr rfl
  intro x _
  rw [integral_finsetSum _ (fun l _ => integrable_finsetSum _ (fun c _ => hi x l c))]
  apply sum_congr rfl
  intro l _
  rw [integral_finsetSum _ (fun c _ => hi x l c)]
  apply sum_congr rfl
  intro c _
  rw [Box.transformed,reflect_eq,integral_const_mul]

theorem sample_eq (neg : Bool) (p : Pair → Ax) (u : ℕ → ℂ) (Y t : ℝ) (hl : 0 < L) :
    r.val u (r.reflect neg p Y t) =
    r.val u (evalAt (fun x => Sheet59.chart (p x) t r.F r.scale Y L neg)) := by
  unfold Box.val integralBox
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro l h
  apply sum_congr rfl
  intro c _
  by_cases hc : 0 < c ∧ r.W ∣ c
  · by_cases hp : (phi r.K r.P).f (log c) = 0
    · simp [entry,hc,hp]
    have hf := r.size.right.1
    have hh := r.size.right.2 l h
    rw [evalAt,Sheet59.evaluate (p x) t Y neg hl (by exact_mod_cast hc.1 : (0:ℝ) < c) r.sp
      (hf.trans hh.1 : (0:ℝ) < l) hf
      (phi_bounds _ _ hc.1 r.size.toLevel.pp hp) ⟨by linarith [hh.1],hh.2⟩]
    rfl
  simp [entry,hc]

end MX59
