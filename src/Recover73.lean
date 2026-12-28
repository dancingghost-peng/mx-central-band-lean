import Bill73
open Finset Filter
noncomputable section
namespace MX73
open MX MX19 MX19.Estimate 
open MX48 (moduli bands band oriented Perm undo preserve invert tile low cut rough)
open MX55 (active55 tileSum highTile activeTags size routeB routeT routeW sorted55 perm55)
open MX71 (fits hasSingle)
open scoped FourierTransform Classical
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
variable {H d X q n k j c t : ℕ} {e : MX48.Ax} {x : Four}

open MX72 (keep D centralTags pack okP err)
open MX53 (Room tau tn)
open Real
variable {P V Q : Finset ℕ} {v w : ℕ} {B : ℝ}


def leftover (H X t : ℕ) (B : ℝ) (V P : Finset ℕ) (k : ℕ) :=
  ∑ e ∈ centralTags H B, ∑ v ∈ V, err H X t e P k v

theorem recover (a : Room H) (hx : H ≤ X) (hu : X < 2*H)
    (ht : t ≤ H/2) (B : ℝ) (hv : ∀ v ∈ V, 0 < v)
    (hp : ∀ p ∈ P, Nat.Prime p) (hw : mods V P k ⊆ Icc 1 H) :
    leftover H X t B V P k ≤ √((∑ w ∈ mods V P k, table H X t B w)*cost H) := by
  apply le_trans (b:=∑ w ∈ mods V P k, tau w * table H X t B w)
  · unfold leftover MX72.err table
    simp only [mul_sum]
    rw [sum_comm (s:=mods V P k)]
    exact sum_le_sum fun e _ => merged hv hp k (fun w => |D H X t w e|) (fun _ => abs_nonneg _)
  exact (le_abs_self _).trans ((Real.sqrt_sq_eq_abs _).symm.le.trans
    (Real.sqrt_le_sqrt (weighted a hx hu ht B hw)))

theorem small_cost (a : Room H) : cost H ≤ 1024*MX53.B^3*H*logScale H^8 := by
  have := MX53.bp
  have h : 0 ≤ 1+log H := by linarith [a.one]
  apply le_trans (b:=4*MX53.B^3*H*(2*logScale H)^8)
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h (by linarith [a.lo,a.oneL]) _) (by positivity)
  apply le_of_eq; ring

theorem budget (a : Room H) {C A : ℝ} (hC : 0 ≤ C)
    (hA : A ≤ C^2*size H (2*j+8)) :
    √(A*cost H) ≤ 32 * MX53.B^2 * C * size H j := by
  have hb := MX53.bp
  have hl := a.pos
  apply Real.sqrt_le_iff.mpr
  refine ⟨by unfold size;positivity,?_⟩
  apply (mul_le_mul hA (small_cost a) (by unfold cost;positivity)
    (by unfold size;positivity)).trans
  rw [size,size,pow_add,mul_comm 2 j,pow_mul]
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ C^2*(H:ℝ)^2)]
end MX73
