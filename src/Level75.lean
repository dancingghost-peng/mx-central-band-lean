import Character75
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

def levels (H Y : ℕ) := (Icc 2 Y).filter fun d => barrier H < d

theorem grouped (a : ℕ → ℂ) (M H : ℕ) (hq : 0 < q) (hu : q ≤ Y) :
    energy a H M q ≤ ∑ v ∈ Icc 1 Y, ∑ d ∈ levels H Y,
    if q = d*v then 1/(v.totient:ℝ) * (packet a M v d / d) else 0 := by
  have : NeZero q := ⟨hq.ne'⟩
  have hm (χ : Ch q) (h : χ ∈ high H q) :
      q/χ.conductor ∈ Icc 1 Y ∧ χ.conductor ∈ levels H Y ∧
        q=χ.conductor*(q/χ.conductor) := by
    have he := (Nat.mul_div_cancel' χ.conductor_dvd_level).symm
    have hp := χ.conductor_ne_zero
    have hn := mt χ.eq_one_iff_conductor_eq_one.mpr (mem_erase.mp (mem_filter.mp h).1).1
    have hv : 0 < q/χ.conductor := Nat.pos_of_dvd_of_pos (show q/χ.conductor ∣ q from
      ⟨χ.conductor,by rw [mul_comm];exact he⟩) hq
    exact ⟨mem_Icc.mpr ⟨hv,(Nat.div_le_self ..).trans hu⟩,
      mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,
        (Nat.le_of_dvd hq χ.conductor_dvd_level).trans hu⟩,(mem_filter.mp h).2⟩,he⟩
  rw [energy,←sum_fiberwise_of_maps_to (s:=high H q) (t:=Icc 1 Y)
    (g:=fun χ => q/χ.conductor) (fun χ h => (hm χ h).1),sum_div]
  apply sum_le_sum
  intro v _
  rw [←sum_fiberwise_of_maps_to (s:=(high H q).filter (fun χ => q/χ.conductor = v))
    (t:=levels H Y) (g:=fun χ : Ch q => χ.conductor)
    (fun χ h => (hm χ (mem_filter.mp h).1).2.1),sum_div]
  apply sum_le_sum
  intro d _
  split
  · rename_i he
    apply le_trans _ (single a M H hq he)
    exact div_le_div_of_nonneg_right (sum_le_sum_of_subset_of_nonneg
      (fun χ h => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp h).1).1,(mem_filter.mp h).2⟩)
      (fun _ _ _ => sq_nonneg _)) (Nat.cast_nonneg _)
  rename_i he
  rw [sum_eq_zero,zero_div]
  intro χ h
  obtain ⟨h₁,h₂⟩ := mem_filter.mp h
  obtain ⟨h₃,h₄⟩ := mem_filter.mp h₁
  exact (he (by rw [←h₂,←h₄];exact (hm χ h₃).2.2)).elim

theorem regroup (a : ℕ → ℂ) (M H : ℕ) (hs : Q ⊆ Icc 1 Y) :
    (∑ q ∈ Q, energy a H M q) ≤
    ∑ v ∈ Icc 1 Y, 1/(v.totient:ℝ) * ∑ d ∈ levels H Y, packet a M v d / d := by
  apply (sum_le_sum fun q h => grouped a M H (mem_Icc.mp (hs h)).1 (mem_Icc.mp (hs h)).2).trans
  rw [sum_comm]
  apply sum_le_sum
  intro v _
  rw [mul_sum,sum_comm]
  apply sum_le_sum
  intro d _
  rw [sum_ite_eq']
  split
  · exact le_rfl
  exact mul_nonneg (by positivity) (div_nonneg (packet_nn ..) (by positivity))

end MX75
