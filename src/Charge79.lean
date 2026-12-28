import Mass79
open Finset Filter
noncomputable section
namespace MX79
open MX Real
open MX53 (tau tn)
open MX76 (U Env slack76 environs)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 20000
variable {H X M N m n p q r g t a b l u i j d : ℕ}
variable {P Q S : Finset ℕ} {G A B : ℝ} {c f : ℕ → ℝ}

def gate (H : ℕ) := logScale H^(600:ℝ)
def price (X : ℕ) := 160*ell X
theorem price_nn (X : ℕ) : 0 ≤ price X := by have := ell_one X;unfold price;positivity

theorem totalU (e : Env H 0) (hx : H ≤ X) (hu : X < 2*H)
    (w : Window H X M N P Q) (hf : goodF f) :
    U H (normF M f * (price X * N * mass X M N P) / gate H) 2 (-500) := by
  have hc : (160:ℝ) ≤ MX76.G76 := by
    unfold MX76.G76
    apply le_trans _ (le_add_of_nonneg_right (exp_pos _).le)
    exact (show (160:ℝ) ≤ 2^(8:ℕ) by norm_num).trans
      (pow_le_pow_right₀ (by norm_num) (by decide))
  have hp : U H (price X) 0 2 :=
    ((e.c (by norm_num) hc).mul (e.logplus hu)).relax (by norm_num) (by norm_num [slack76])
  rw [show normF M f * (price X * N * mass X M N P) =
    normF M f * N * price X * mass X M N P by ring]
  exact ((((scaleF e w hf).mul hp).mul (massU e hx hu w)).div
    (le_refl (logScale H^(600:ℝ)))).relax (by norm_num) (by norm_num)

theorem lower_gate : ∀ᶠ H : ℕ in atTop, 1 ≤ gate H ∧ gate H ≤ MX77.y0 H := by
  filter_upwards [MX53.room53,MX78.y_grows 600] with H h ht
  exact ⟨Real.one_le_rpow h.oneL (by norm_num),ht⟩

theorem actual_price (e : Env H 0) (hx : H ≤ X) (hu : X < 2*H)
    (w : Window H X M N P Q) (hf : goodF f) :
    normF M f * (price X * N * mass X M N P / gate H) ≤ (H/logScale H^(250:ℝ))^2 := by
  have ha := (totalU e hx hu w hf).le
  rw [←mul_div_assoc,div_pow,←Real.rpow_mul_natCast e.room.pos.le,
    show (250:ℝ)*(↑(2:ℕ):ℝ)=500 by norm_num]
  rw [Real.rpow_neg e.room.pos.le,←div_eq_mul_inv,Real.rpow_two] at ha
  exact ha

end MX79

