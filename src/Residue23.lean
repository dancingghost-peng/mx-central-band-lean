import JoinPhase19
open Finset
open MeasureTheory Real FourierTransform
open scoped FourierTransform ContDiff
noncomputable section
namespace MX19
set_option autoImplicit false
set_option maxHeartbeats 2200000
open MX18

variable {c z w : ℕ} {x y : ℤ}

theorem unit_ab (hz : z ∈ unitsK c) :
    (c:ℤ) ∣ (z:ℤ)*Nat.gcdA z c - 1 := by
  have he := Nat.gcd_eq_gcd_ab z c
  rw [(mem_filter.mp hz).2.gcd_eq_one,Nat.cast_one] at he
  exact ⟨-Nat.gcdB z c,by linarith⟩

theorem coprime_of_lift {a b m : ℤ} (h : m ∣ a*b-1) : IsCoprime a m := by
  obtain ⟨s,hs⟩ := h
  exact ⟨b,-s,by linear_combination hs⟩

theorem lift_choose (hc : 0 < c) (hx : IsCoprime x (c:ℤ)) :
    ∃ z ∈ unitsK c, (c:ℤ) ∣ x*z-1 := by
  obtain ⟨a,b,h⟩ := hx
  let z := (a%(c:ℤ)).toNat
  have hp : (0:ℤ) < c := by omega
  have hz : (z:ℤ) = a%c := Int.toNat_of_nonneg (Int.emod_nonneg _ hp.ne')
  have l : z < c := by have := Int.emod_lt_of_pos a hp; omega
  have hv : (c:ℤ) ∣ x*z-1 := by
    refine ⟨-b-x*(a/c),?_⟩
    rw [hz,Int.emod_def]
    linear_combination h
  exact ⟨z,mem_filter.mpr ⟨mem_range.mpr l,
    (coprime_of_lift (show (c:ℤ) ∣ (z:ℤ)*x-1 by rw [mul_comm]; exact hv)).natCoprime⟩,hv⟩

theorem lift_unique (hz : z ∈ unitsK c) (hw : w ∈ unitsK c)
    (ha : (c:ℤ) ∣ x*z-1) (hb : (c:ℤ) ∣ x*w-1) : z = w := by
  have he : (c:ℤ) ∣ (z:ℤ)-w := by
    apply (coprime_of_lift ha).symm.dvd_of_dvd_mul_left
    rw [mul_sub,← sub_sub_sub_cancel_right (x*z) (x*w) 1]
    exact dvd_sub ha hb
  have hz' := mem_range.mp (mem_filter.mp hz).1
  have hw' := mem_range.mp (mem_filter.mp hw).1
  have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs he (by omega)
  omega

theorem lift_iff (hz : z ∈ unitsK c) :
    ((c:ℤ) ∣ x*z-1) ↔ ((c:ℤ) ∣ x-Nat.gcdA z c) := by
  have hi : (c:ℤ) ∣ Nat.gcdA z c*z-1 := by rw [mul_comm]; exact unit_ab hz
  constructor
  · intro h
    apply (mem_filter.mp hz).2.isCoprime.symm.dvd_of_dvd_mul_right
    rw [sub_mul,← sub_sub_sub_cancel_right (x*z) (Nat.gcdA z c*z) 1]
    exact dvd_sub h hi
  · intro h
    rw [show x*z-1 = (x-Nat.gcdA z c)*z+(Nat.gcdA z c*z-1) by ring]
    exact dvd_add (dvd_mul_of_dvd_left h _) hi

theorem units_for_shift {r b q u n : ℤ}
    (hr : IsCoprime r (c:ℤ)) (hn : n = b+r*q)
    (hu : (c:ℤ) ∣ b*(r*u-1)) :
    IsCoprime n (c:ℤ) ↔ IsCoprime (q+b*u) (c:ℤ) := by
  obtain ⟨s,hs⟩ := hu
  have he : r*(q+b*u) = n+(c:ℤ)*s := by linear_combination hs-hn
  rw [← show IsCoprime (r*(q+b*u)) (c:ℤ) ↔ IsCoprime (q+b*u) (c:ℤ)
    from ⟨fun h => h.of_isCoprime_of_dvd_left (dvd_mul_left _ _),hr.mul_left⟩,he]
  constructor
  · rintro ⟨a,d,h⟩
    exact ⟨a,d-a*s,by linear_combination h⟩
  · rintro ⟨a,d,h⟩
    exact ⟨a,d+a*s,by linear_combination h⟩
end MX19
