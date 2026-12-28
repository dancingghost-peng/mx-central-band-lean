import Prime55
open Finset Filter
noncomputable section
namespace MX55
open MX MX19 MX19.Estimate MX48 MX49 MX50 MX53 MX54
open scoped FourierTransform ContDiff Classical
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000
open Real
variable {H W X i d t n : ℕ} {hw : 0 < W} {Q : Finset ℕ} {b : ℝ}

variable {e : Ax} {v : ℕ}
theorem harm55 (a : Room H) : ∑ c ∈ carriers H, invs c ≤ (logScale H)^8 := by
  have h := harmonic_le_one_add_log H
  simp only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] at h
  have ht : (∑ j ∈ Icc 1 H, (j:ℝ)⁻¹)^2 ≤ (logScale H)^4 :=
    (pow_le_pow_left₀ (sum_nonneg fun _ _ => by positivity) h 2).trans (log_room a (by omega))
  simp only [carriers,invs,sum_product,←mul_sum,←sum_mul]
  rw [←sq,←sq,show (8:ℕ)=4*2 by decide,pow_mul]
  exact pow_le_pow_left₀ (sq_nonneg _) ht 2

theorem local55 (sw : PrimeSW H) (a : Room H) (ht : t ≤ H) (hv : 0 < v) (hv' : v ≤ H)
    {χ : Ch d} (hd : 2 ≤ d) (hu : (d:ℝ) ≤ (logScale H)^400) (hχ : χ ∈ prim d) :
    ‖∑ x ∈ live55 H t v e, χ (x.prod:ZMod d)‖ ≤ size H 396 := by
  have hm (x : Four) (hx : x ∈ live55 H t v e) : freeze x ∈ carriers H := by
    have hh := (mem_filter.mp hx).2
    have he : 0 < mass55 (freeze x)*pick x := by rw [fact];omega
    have hp : 0 < mass55 (freeze x) := Nat.pos_of_ne_zero (left_ne_zero_of_mul he.ne')
    have hk : 0 < pick x := Nat.pos_of_ne_zero (right_ne_zero_of_mul he.ne')
    apply moved55 hp
    apply (Nat.le_mul_of_pos_right _ hk).trans
    rw [fact];omega
  rw [←sum_fiberwise_of_maps_to (g:=freeze) hm]
  apply (norm_sum_le _ _).trans
  apply (sum_le_sum fun c _ => single55 (e:=e) sw a ht hv hv' hd hu hχ c).trans
  rw [←mul_sum]
  have hl := a.pos
  apply (mul_le_mul_of_nonneg_left (harm55 a) (by unfold size;positivity : 0 ≤ size H 404)).trans
  unfold size
  exact le_of_eq (by field_simp)

end MX55
