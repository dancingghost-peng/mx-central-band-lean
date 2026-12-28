import Lift54
open Finset Filter
noncomputable section
namespace MX54
open MX MX18 MX19 MX19.Estimate MX48 MX49 MX50 MX53
open scoped FourierTransform ContDiff Classical
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 12000
open Real

open DirichletCharacter
variable {q d Y v : ℕ} {C : Finset Four}
def ticket (C : Finset Four) (Y v d : ℕ) :=
  10*(v:ℝ)/(Y*v.totient) * packet C v d
theorem ticket_nn (C : Finset Four) (Y v d : ℕ) : 0 ≤ ticket C Y v d :=
  mul_nonneg (by positivity) (packet_nn ..)

theorem one_ticket (C : Finset Four) (hq : 0 < q) (hy : 0 < Y) (hl : Y ≤ 10*q)
    (he : q=d*v) :
    (∑ χ ∈ ((univ : Finset (Ch q)).erase 1).filter (fun χ => χ.conductor = d),
      ‖wave C χ‖^2) / q.totient ≤ ticket C Y v d := by
  have hd : 0 < d := Nat.pos_of_dvd_of_pos (by rw [he];exact dvd_mul_right ..) hq
  have hv : 0 < v := Nat.pos_of_dvd_of_pos (by rw [he];exact dvd_mul_left ..) hq
  have ha := Nat.totient_pos.mpr hd
  have hb := Nat.totient_pos.mpr hv
  have hc := Nat.totient_pos.mpr hq
  apply (div_le_div_of_nonneg_right (primitive_bound C hq he) (Nat.cast_nonneg _)).trans
  rw [ticket,packet,←mul_assoc,div_eq_mul_one_div,mul_comm _ (1 / (q.totient:ℝ))]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [div_mul_div_comm,div_le_div_iff₀ (by positivity) (by positivity)]
  have h : d.totient*v.totient ≤ q.totient := he.symm ▸ Nat.totient_super_multiplicative d v
  calc
    _ = (Y:ℝ)*(d.totient*v.totient) := by ring
    _ ≤ (10*(q:ℝ))*q.totient := mul_le_mul (by exact_mod_cast hl) (by exact_mod_cast h)
      (by positivity) (by positivity)
    _ = _ := by rw [he];push_cast;ring

theorem by_level (C : Finset Four) (hq : 0 < q) (hl : Y ≤ 10*q) (hu : q ≤ Y) :
    ∑ y ∈ units q, (err C q y)^2 ≤
    ∑ v ∈ Icc 1 Y, ∑ d ∈ Icc 2 (Y/v), if q=d*v then ticket C Y v d else 0 := by
  have : NeZero q := ⟨hq.ne'⟩
  let S := (univ : Finset (Ch q)).erase 1
  have hm (χ : Ch q) (h : χ ∈ S) :
      q/χ.conductor ∈ Icc 1 Y ∧ χ.conductor ∈ Icc 2 (Y/(q/χ.conductor)) ∧
        q=χ.conductor*(q/χ.conductor) := by
    have he := (Nat.mul_div_cancel' χ.conductor_dvd_level).symm
    have hp := χ.conductor_ne_zero
    have hn := mt χ.eq_one_iff_conductor_eq_one.mpr (mem_erase.mp h).1
    have hv : 0 < q/χ.conductor := Nat.pos_of_dvd_of_pos (show q/χ.conductor ∣ q from
      ⟨χ.conductor,by rw [mul_comm];exact he⟩) hq
    exact ⟨mem_Icc.mpr ⟨hv,(Nat.div_le_self ..).trans hu⟩,
      mem_Icc.mpr ⟨by omega,(Nat.le_div_iff_mul_le hv).mpr (he.ge.trans hu)⟩,he⟩
  rw [variance C hq,←sum_fiberwise_of_maps_to (s:=S) (t:=Icc 1 Y)
    (g:=fun χ => q/χ.conductor) (fun χ h => (hm χ h).1),sum_div]
  apply sum_le_sum
  intro v _
  rw [←sum_fiberwise_of_maps_to (s:=S.filter (fun χ => q/χ.conductor = v)) (t:=Icc 2 (Y/v)) (g:=fun χ : Ch q => χ.conductor)
    (fun χ h => (mem_filter.mp h).2 ▸ (hm χ (mem_filter.mp h).1).2.1),sum_div]
  apply sum_le_sum
  intro d _
  split
  · rename_i he
    apply le_trans _ (one_ticket C hq (hq.trans_le hu) hl he)
    exact div_le_div_of_nonneg_right (sum_le_sum_of_subset_of_nonneg
      (fun χ h => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp h).1).1,(mem_filter.mp h).2⟩)
      (fun _ _ _ => sq_nonneg _)) (Nat.cast_nonneg _)
  rename_i he
  rw [sum_eq_zero,zero_div]
  intro χ h
  obtain ⟨h₁,h₂⟩ := mem_filter.mp h
  obtain ⟨h₃,h₄⟩ := mem_filter.mp h₁
  exact (he (by rw [←h₂,←h₄];exact (hm χ h₃).2.2)).elim

theorem regroup (C : Finset Four) {s : Finset ℕ} (hs : ∀ q ∈ s, 0 < q ∧ Y ≤ 10*q ∧ q ≤ Y) :
    (∑ q ∈ s, ∑ y ∈ units q, (err C q y)^2) ≤
    ∑ v ∈ Icc 1 Y, 10*(v:ℝ)/(Y*v.totient) * ∑ d ∈ Icc 2 (Y/v), packet C v d := by
  apply (sum_le_sum fun q h => by_level C (hs q h).1 (hs q h).2.1 (hs q h).2.2).trans
  rw [sum_comm]
  apply sum_le_sum
  intro v _
  rw [mul_sum,sum_comm]
  apply sum_le_sum
  intro d _
  rw [sum_ite_eq']
  split
  · exact le_rfl
  exact ticket_nn ..
end MX54
