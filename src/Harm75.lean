import Damping75
open Finset Filter
noncomputable section
namespace MX75
open MX MX19 MX19.Estimate MX19.Estimate.Spec
open MX72 (centralTags)
open MX73 (allowed primes liftD changes old price)
open MX74 (floorSide gap chargeTag Sieve)
open Real
open scoped FourierTransform Classical ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 20000
variable {H d X M N l u R Z r W k t : ℕ} {P : Finset ℕ} {B : ℝ}

open MX54 (Ch prim LS)
open MX55 (barrier size)
open MX72 (keep D)
open MX48 (Ax)
variable {a b : ℕ → ℂ} {v q Y j : ℕ} {e : Ax} {Q : Finset ℕ}

variable {f g : (s : ℕ) → Ch s → ℂ}
open MX74 (I J m0 n0 number_zero step_mass weight period lowerWave upperWave)
open MX73.Shift (E)
variable {A C : Finset Two}

variable {s : ℝ}
def factor (p : ℕ) := (1 - 1/(p:ℝ))⁻¹
def mass (N : ℕ) := ∏ p ∈ (N+1).primesBelow, factor p

theorem finite_damp (hs : 0 < s) (r : ℕ) :
    (∑ n ∈ range (r+2), rho s n) ≤ 1+(1-damp s (r+1))/s := by
  induction r with
  | zero => simp [Finset.sum_range_succ,rho,damp]
  | succ r ih =>
    rw [show r+1+2=r+2+1 by omega,Finset.sum_range_succ]
    apply (add_le_add ih (one_step hs (r+1) (by omega))).trans
    exact le_of_eq (by rw [add_assoc,←add_div];ring)

theorem damped (hs : 0 < s) (N : ℕ) :
    (∏ p ∈ (N+1).primesBelow, (1 - rho s p)⁻¹) ≤ 1+1/s := by
  apply le_of_tendsto (sum_rho hs.le N)
  apply Filter.Eventually.of_forall
  intro F
  let T := F.image (fun n : (N+1).smoothNumbers => (n:ℕ))
  let r := T.sup id
  have he : (∑ n ∈ F, rho s n) = ∑ n ∈ T, rho s n :=
    (sum_image (f:=rho s) (s:=F) (g:=fun n : (N+1).smoothNumbers => (n:ℕ))
      (fun i _ j _ h => Subtype.ext h)).symm
  have ht : T ⊆ range (r+2) := by
    intro n hn
    have hh : n ≤ r := le_sup (f:=id) hn
    exact mem_range.mpr (by omega)
  rw [he]
  apply (sum_le_sum_of_subset_of_nonneg ht (fun _ _ _ => rho_nn ..)).trans
  apply (finite_damp hs r).trans
  exact add_le_add_right (div_le_div_of_nonneg_right
    (sub_le_self _ (by unfold damp;positivity)) hs.le) _

theorem lower_mass (N : ℕ) : log ((N:ℝ)+1) ≤ mass N := by
  have ha := log_add_one_le_harmonic N
  simp only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] at ha
  have hf := sum_rho (le_refl 0) N
  let F := (Icc 1 N).attach
  let g : {n // n ∈ Icc 1 N} → (N+1).smoothNumbers :=
    fun n => ⟨n.1,Nat.mem_smoothNumbers_of_lt (mem_Icc.mp n.2).1
      (Nat.lt_succ_of_le (mem_Icc.mp n.2).2)⟩
  have hh := (hf.summable.sum_le_tsum (F.image g) (fun n _ => rho_nn ..)).trans_eq hf.tsum_eq
  rw [sum_image (show Set.InjOn g ↑F from fun _ _ _ _ h => Subtype.ext (congrArg (fun n : (N+1).smoothNumbers => (n:ℕ)) h))] at hh
  have he : ∀ n, rho 0 n = (n:ℝ)⁻¹ := fun n => by simp [rho,damp]
  have hv : (∑ x ∈ F, rho 0 (g x)) = ∑ x ∈ Icc 1 N, (x:ℝ)⁻¹ := by
    rw [←Finset.sum_attach (Icc 1 N) (fun n => (n:ℝ)⁻¹)]
    exact sum_congr rfl fun x _ => he _
  rw [hv] at hh
  simp only [he] at hh
  rw [Nat.cast_succ] at ha
  unfold mass factor
  simp only [one_div]
  exact ha.trans hh

end MX75
