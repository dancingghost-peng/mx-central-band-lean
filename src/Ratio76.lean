import Actual76
open Finset Filter
noncomputable section
namespace MX76
open MX MX19 MX19.Estimate MX19.Estimate.Spec
open MX72 (centralTags keep)
open MX75 (mass)
open Real
open scoped FourierTransform Classical ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 20000
variable {H d X M N l u R Z r W k t Y v n m p q : ℕ} {P Q : Finset ℕ} {B : ℝ}

open MX72 (carrier pass)
variable {S : Finset Four} {x : Four}

open MX73 (once goodV)
open MX75 (chosen)
open MX72 (switched)
variable {y z w a b i j : ℕ}

open MX48 (moduli bands band)
theorem actual_u (h : MX53.Room H)
    (g : Suitable (logScale H) B (s0 (logScale H)) (a0 (logScale H))
      (b0 (logScale H)) (c0 (logScale H)) (k0 (logScale H)))
    (hd : d ∈ bands (moduli H X B)) : 2*(2*2^d) ≤ H := by
  have f := framed h rfl g
  have he := (window h hd).2
  apply f.below
  rw [Nat.cast_mul,Nat.cast_ofNat]
  apply (mul_le_mul (by linarith [add_one_le_exp 1] : (2:ℝ) ≤ exp 1) he
    (Nat.cast_nonneg _) (exp_pos _).le).trans
  rw [←exp_add,exp_le_exp]
  linarith [f.nn,f.size,h.large]

theorem vrat (hu : 2*(2*l) ≤ H) (hl : 0 < l) :
    (↑(2*H/l:ℕ):ℝ)/(↑(H/(2*(2*l)):ℕ):ℝ) ≤ 16 := by
  let m := H/(2*(2*l))
  have hm : 1 ≤ m := (Nat.le_div_iff_mul_le (by positivity : 0<2*(2*l))).mpr (by simpa using hu)
  have he := Nat.lt_mul_div_succ H (by positivity : 0<2*(2*l))
  change H < 2*(2*l)*(m+1) at he
  have hu' := Nat.div_mul_le_self (2*H) l
  have hb : 2*H/l ≤ 16*m := by
    apply le_of_mul_le_mul_right _ hl
    nlinarith
  change _/(m:ℝ) ≤ _
  apply (div_le_iff₀ (by exact_mod_cast hm : (0:ℝ)<m)).mpr
  exact_mod_cast hb

end MX76
