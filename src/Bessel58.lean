import Flow58
open Finset Filter
noncomputable section
namespace MX58
open MX MX18 MX19 MX19.Estimate MX19.Estimate.Spec MX19.Family
open scoped FourierTransform ContDiff Classical
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 14000
open Real

variable {q R P A b M k s N Y B W : ℕ} {D : Finset ℕ} {Z : ℝ}
variable {S I : Finset ℕ} {T L F η V : ℝ} {v u : ℕ → ℂ}

variable {χ : ℝ → ℂ} {sg : ℤ} {i : ℕ} {t : ℝ}
inductive Mode (χ : ℝ → ℂ) (sg : ℤ) (t : ℝ) (j : ℕ) : ℂ → Prop
| empty : Mode χ sg t j 0
| realLine (v c : ℂ) (hv : |v.im| ≤ 7/64) (hc : ‖c‖ ≤ 1)
    (hj : j = 0 ∨ ((2:ℝ)^j)^2 ≤ ‖mult v‖) :
    Mode χ sg t j (c * transform χ t (waveKernel sg v))
| hol (k : ℕ) (h : sg = 1) (hk : 2 ≤ k) (he : Even k) (hj : j = Nat.log 2 (k-1)) :
    Mode χ sg t j (transform χ t (holKernel k))

theorem continuous_mode (x : ℝ) :
    Mode χ sg t (boxJ x) (transformE χ sg t x) := by
  rw [transformE,←one_mul (transform ..)]
  apply Mode.realLine _ _ (by norm_num) (by simp)
  by_cases hx : boxJ x = 0
  · exact .inl hx
  right
  apply (pow_le_pow_left₀ (by positivity) (shell_low x hx) 2).trans
  rw [mult,norm_mul,norm_neg,norm_pow,Complex.norm_real,Real.norm_eq_abs,
    sq_abs,sq_abs,mul_pow,show ‖(4:ℂ)‖ = 4 by norm_num]
  exact le_of_eq (by ring)

def ht58 (i : ℕ) := 4*(2:ℝ)^i
def decay58 (V t : ℝ) (i : ℕ) := V*(1+|t|)^208/((2:ℝ)^i)^204
def kernelFee (ε : ℝ) (H : ℕ) (R : ℝ) :=
  (slack ε H)^104 * (spread ε 0 H)^204 * (1+R^(7/64:ℝ))

def Controls (χ : ℝ → ℂ) (sg : ℤ) (V : ℝ) :=
  0 ≤ V ∧ ∀ t i z, Mode χ sg t i z → ‖z‖ ≤ decay58 V t i

theorem controls {δ : ℝ} (hd : 0 < δ) (hD : 1 ≤ V) (p : Test) :
    ∀ᶠ H : ℕ in atTop, ∀ (q : Test) (χ : ℝ → ℂ) (R : ℝ),
      Fit q H δ V R → (∃ c, ∀ x, q.f x = p.f (x+c)) →
      (∀ x, χ (Real.exp x) = q.f x) → ∀ sg : ℤ, sg=1 ∨ sg= -1 →
      Controls χ sg (kernelFee δ H R) := by
  obtain ⟨C,hc,h⟩ := uniform_ratio (delta_pos hd)
  have h0 : 0 ≤ maxPrice C := le_trans (by positivity) (le_max_left _ _)
  filter_upwards [prepared hd h0 hD p,ready hd (le_refl 0) 0] with H he hH
  intro q χ R hf hq ha sg hs
  let E := 1+R^(7/64:ℝ)
  have hE : 0 ≤ E := by have := hf.nonneg; unfold E;positivity
  have hb := hH.2.2
  let w : Prepared q χ (delta δ) C (slack δ H) (spread δ 0 H) E :=
    ⟨delta_pos hd,min_le_left ..,hc,h,he hf hq,ha,bk313_30.feed hd⟩
  have hV : 0 ≤ kernelFee δ H R := by
    change 0 ≤ _ * E
    positivity
  refine ⟨hV,?_⟩
  intro t i z hm
  cases hm with
  | empty => rw [norm_zero];unfold decay58;positivity
  | realLine v c hv hc hi => exact (hb.osc hE (w.maass hs t v c hv hc hi)).decay
  | hol k _ hk hv hi =>
    subst i
    exact (hb.osc hE (w.holo hk hv t (Or.inr (weight_height hk)))).decay

theorem fee_power {δ R : ℝ} {H : ℕ} (hh : 1 ≤ (H:ℝ)) :
    kernelFee δ H R = (H:ℝ)^(δ*(308/600))*(1+R^(7/64:ℝ)) := by
  have hp := zero_lt_one.trans_le hh
  unfold kernelFee spread slack
  rw [Real.rpow_zero,mul_one,←pow_add,←Real.rpow_mul_natCast hp.le]
  norm_num
  left
  congr 1
  ring

end MX58
