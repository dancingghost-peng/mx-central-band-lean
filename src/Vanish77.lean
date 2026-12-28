import Leak77
import FreeTable77
open Finset Filter
noncomputable section
namespace MX77
open MX MX19 MX19.Estimate MX19.Estimate.Spec
open MX48 (tile low high Ax oriented Perm moduli bands band)
open MX55 (active55 size)
open MX72 (keep D Central)
open Real
open scoped FourierTransform Classical ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 20000
variable {H d X M N k j p r t n m l u q v Y R Z w y z W : ℕ}
variable {e : Ax} {x : Four} {B : ℝ} {P Q : Finset ℕ}

open MX76 (U slack76 environs)
theorem negligible (A : ℝ) : ∀ᶠ H : ℕ in atTop, ∀ X, H ≤ X → X < 2*H →
    U H (∑ n ∈ leak (y0 H) (d0 H) X, burden X n) 1 (-A) := by
  filter_upwards [environs 0,gap_tail (2*A+100)] with H e hg
  intro X hl hu
  have hn := e.room.big
  have hx : 1<X := by omega
  have h1 := e.xup hu
  have h2 := ((e.c (exp_pos _).le e.ew).mul (e.logplus hu)).down (MX75.pos_stock X).le
    (MX75.upper_mass hx)
  have h3 := e.c (by norm_num : (0:ℝ) ≤ 4)
    (by linarith [add_one_le_exp (4:ℝ),e.ew] : (4:ℝ) ≤ MX76.G76)
  have h4 : U H (farSum (y0 H) X (d0 H)) 0 (-(2*A+100)) :=
    ⟨e.room,by unfold farSum;positivity,by rw [Real.rpow_zero,one_mul];exact hg X⟩
  have he := ((h1.mul h4).mul (h3.mul (h1.mul (h2.npow 63)))).down (sq_nonneg _)
    (burden_bound (y0 H) (d0 H) X)
  have hp : 0 ≤ ∑ n ∈ leak (y0 H) (d0 H) X, burden X n :=
    sum_nonneg (fun _ _ => by unfold burden MX53.tau;positivity)
  have hf := he.pow (1/2) (by norm_num)
  rw [←Real.sqrt_eq_rpow,Real.sqrt_sq hp] at hf
  exact hf.relax (by norm_num) (by norm_num [slack76];linarith)
end MX77
