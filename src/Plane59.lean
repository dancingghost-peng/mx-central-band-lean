import Separate59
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
structure Box (H : ℕ) (δ : ℝ) where
  N : ℕ
  B : ℕ
  W : ℕ
  P : ℕ
  A : ℕ
  K : MX48.Scale
  Z : ℝ
  F : ℝ
  L : ℝ
  η : ℝ
  sg : ℤ
  D : Finset ℕ
  S : Finset ℕ
  C : Finset ℕ
  a : ℕ
  b : ℕ
  j : ℕ
  U : ℕ
  z : ℕ
  E : Finset Pair
  raw : Raw N B W L η (cutoff (center58 A Z F K P B)) sg
  size : Size N B W P A D S Z F L η
  cost : L ≤ (H:ℝ)^(δ/100)
  low : ((center58 A Z F K P B)^2)⁻¹ ≤ (H:ℝ)^16
  high : 80*π*center58 A Z F K P B ≤ slack δ H
  sign : sg=1 ∨ sg= -1
  pl : Plane58 a b j U z E D
  out : ∀ c ∉ C, 0 < c → W ∣ c → (phi K P).f (log c) = 0

variable {H : ℕ} {δ : ℝ}
def Box.val (r : Box H δ) (u : ℕ → ℂ) (G : Pair → ℕ → ℕ → ℂ) :=
  integralBox r.W r.B r.A r.a r.b r.j r.U r.sg r.E r.S r.C u (phi r.K r.P) G

def Box.price (r : Box H δ) :=
  let ξ := center58 r.A r.Z r.F r.K r.P r.B
  (4^208*lineMass mother 208*9216)*(H:ℝ)^δ*Real.sqrt r.B*ram r.A*
    (1+((ξ^2)⁻¹)^(7/64:ℝ))*
    Real.sqrt ((1+r.Z/r.P)*detBill r.D r.b r.j r.U r.z*((1+r.F/r.N)*r.S.card))

theorem coef_le (G : Chart) (x : Pair) {J : ℝ} (hJ : 0 < J)
    (hs : sobCost (G x) 211 ≤ J) (w : Plane) : ‖coef G J w x‖ ≤ 1 := by
  rw [coef,norm_div,Complex.norm_real,Real.norm_eq_abs,MX19.allowance,abs_of_pos (by positivity),
    div_le_iff₀ (by positivity),one_mul,le_div_iff₀ (by positivity),mul_comm]
  exact (smooth_decay (G x) _ w).trans hs

theorem plane_bound (hd : 0 < δ) :
    ∀ᶠ H : ℕ in atTop, ∀ (r : Box H δ) (u : ℕ → ℂ) (G : Chart) {J : ℝ},
      0 < J → (∀ x ∈ r.E, sobCost (G x) 211 ≤ J) → (∀ l ∈ r.S, ‖u l‖ ≤ 1) →
      ‖r.val u (evalAt G)‖ ≤ (J * ∫ w : Plane, snow w)*r.price := by
  filter_upwards [projected58 hd] with H ht
  intro r u G J hJ he hu
  rw [Box.val,separate r.pl G u _ hJ r.out,← (param_mass J 208).2,←integral_mul_const]
  apply norm_integral_le_of_norm_le ((param_mass J 208).1.mul_const r.price)
  filter_upwards with w
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos
    (show 0 < MX19.allowance J 208 w by unfold MX19.allowance;positivity)]
  have h := ht r.K r.raw r.size r.cost r.low r.high r.sign r.pl (coef G J w)
    (rightTwist u (w 1)) w (fun x hx => coef_le G x hJ (he x hx) w)
    (fun l hl => by simpa only [rightTwist,norm_mul,norm_star,osc_norm,mul_one] using hu l hl)
  apply (mul_le_mul_of_nonneg_left h (show 0 ≤ MX19.allowance J 208 w by unfold MX19.allowance;positivity)).trans
  apply le_of_eq
  unfold freeCost Box.price
  dsimp only
  ring

end MX59
