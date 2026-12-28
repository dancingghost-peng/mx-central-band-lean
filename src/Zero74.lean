import Mask74
open Finset Filter
noncomputable section
namespace MX74
open MX MX19 MX19.Estimate MX73.Shift
open MX54 (nearInt)
open Real
open scoped FourierTransform Classical ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 20000
variable {H d X M N p r h k U V w T : ℕ} {P : Finset ℕ}

theorem pr_mem (hh : h ∈ primitive d U) : h ∈ freq (d*U) ∧ h.Coprime U := mem_filter.mp hh

theorem rigid (hu : 0 < U) (hv : 0 < V) (hh : h ∈ primitive d U)
    (hk : k ∈ primitive d V) (he : det d U V h k = 0) : U = V ∧ h = k := by
  have he' : det d V U k h = 0 := sub_eq_zero.mpr (sub_eq_zero.mp he).symm
  have eq : U = V := Nat.dvd_antisymm
    ((pr_mem hh).2.symm.dvd_of_dvd_mul_left (left_dvd he))
    ((pr_mem hk).2.symm.dvd_of_dvd_mul_left (left_dvd he'))
  subst V
  exact ⟨rfl,sign_inj (pr_mem hh).1 (pr_mem hk).1
    (mul_right_cancel₀ (by exact_mod_cast hu.ne' : (U:ℤ) ≠ 0) (sub_eq_zero.mp he))⟩

theorem rate_pos (M w h : ℕ) : 0 ≤ rate M w h := by unfold rate;positivity

def diagonal (M d U V h k : ℕ) : ℝ :=
  if det d U V h k = 0 then rate M (d*U) h * rate M (d*V) k else 0

theorem zero_bound (hd : 0 < d) (hm : d ≤ M) (hu : 0 < U) (hv : 0 < V)
    (ht : U ≤ T) :
    (∑ h ∈ primitive d U, ∑ k ∈ primitive d V, diagonal M d U V h k) ≤
      if U = V then 4*((d:ℝ)*T/M)*(1+log (d*T:ℝ)) else 0 := by
  have hM := hd.trans_le hm
  have hw := Nat.mul_pos hd hu
  by_cases e : U = V
  · subst V
    rw [if_pos rfl]
    apply le_trans (b:=∑ h ∈ freq (d*U), rate M (d*U) h)
    · apply le_trans _ (sum_le_sum_of_subset_of_nonneg (show primitive d U ⊆ freq (d*U) from filter_subset _ _)
        (fun h _ _ => rate_pos M (d*U) h))
      apply sum_le_sum
      intro h hh
      rw [sum_eq_single_of_mem h hh]
      · have he : det d U U h h = 0 := sub_self _
        rw [diagonal,if_pos he]
        exact mul_le_of_le_one_right (rate_pos ..) (major hM hw (pr_mem hh).1).1
      intro k hk hne
      exact if_neg (fun he => hne (rigid hu hu hh hk he).2.symm)
    apply (moments hM hw).1.trans
    have hl := Real.log_nonneg (by exact_mod_cast hw : 1 ≤ (↑(d*U):ℝ))
    have hc : (↑(d*U):ℝ) ≤ d*T := by rw [Nat.cast_mul];gcongr
    have hh := Real.log_le_log (by positivity) hc
    gcongr
  rw [if_neg e]
  apply le_of_eq
  apply sum_eq_zero
  intro h hh
  apply sum_eq_zero
  intro k hk
  exact if_neg (fun he => e (rigid hu hv hh hk he).1)

theorem det_cost (hd : 0 < d) (hm : d ≤ M) (hu : 0 < U) (hv : 0 < V)
    (hs : U ≤ T) (ht : V ≤ T) :
    (∑ h ∈ primitive d U, ∑ k ∈ primitive d V,
      √|(det d U V h k:ℝ)| * rate M (d*U) h * rate M (d*V) k)
      ≤ 48*(T:ℝ)^3*(1+log (d*T:ℝ))^2 := by
  apply le_trans _ (weighted_det hd hm hu hv hs ht)
  apply le_trans (b:=∑ h ∈ primitive d U, ∑ k ∈ freq (d*V),
      √|(det d U V h k:ℝ)| * rate M (d*U) h * rate M (d*V) k)
  · apply sum_le_sum
    intro h _
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      fun _ _ _ => by unfold rate;positivity
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    fun _ _ _ => sum_nonneg fun _ _ => by unfold rate;positivity

end MX74
