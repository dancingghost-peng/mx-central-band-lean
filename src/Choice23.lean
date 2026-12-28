import Cut23
import Pair23
open Finset
open MeasureTheory Real FourierTransform
open scoped FourierTransform ContDiff
noncomputable section
namespace MX19
set_option autoImplicit false
set_option maxHeartbeats 2200000
open MX18

open MX
variable {q n B R j k : ℕ} {r : ℤ}

theorem gcd_shift23 {x y a m : ℤ} (e : x = y + a*m) :
    IsCoprime x m ↔ IsCoprime y m := by
  rw [e]
  constructor
  · rintro ⟨u,v,h⟩
    exact ⟨u,v+u*a,by linear_combination h⟩
  · rintro ⟨u,v,h⟩
    exact ⟨u,v-u*a,by linear_combination h⟩

theorem unit_equiv23 (hq : 0 < q) (he : (n:ℤ) = B + r*q)
    (hr : IsCoprime r (B:ℤ)) :
    n%q ∈ units q ↔ IsCoprime (n:ℤ) (B:ℤ) := by
  have hg : (n%q).Coprime q ↔ n.Coprime q := by
    rw [Nat.coprime_iff_gcd_eq_one,Nat.coprime_iff_gcd_eq_one,← Nat.gcd_rec q n,Nat.gcd_comm]
  have h₁ := gcd_shift23 he
  have h₂ := gcd_shift23 (show (n:ℤ) = r*q+1*B by rw [he];ring)
  rw [units,mem_filter,mem_range,and_iff_right (Nat.mod_lt _ hq),hg,
    ← Nat.isCoprime_iff_coprime,h₁,h₂]
  exact ⟨fun h => hr.mul_left h.symm, fun h => h.of_mul_left_right.symm⟩

theorem far_choice23 (hq : 0 < q) (hr : (R:ℤ)<r ∨ r < -(R:ℤ))
    (he : (n:ℤ) = (k:ℤ)*j+r*q) :
    ¬(n ≤ k*j+q*R ∧ k*j ≤ n+q*R) := by
  intro h
  have h₁ : (n:ℤ) ≤ k*j+q*R := by exact_mod_cast h.1
  have h₂ : (k:ℤ)*j ≤ n+q*R := by exact_mod_cast h.2
  rcases hr with h|h <;> nlinarith [mul_lt_mul_of_pos_right h (show (0:ℤ) < q by omega)]

namespace Lane
variable (s : Lane) {n q q' k j j' : ℕ}

theorem cp_left : IsCoprime s.r (s.b:ℤ) :=
  s.unit.of_isCoprime_of_dvd_right (by rw [Nat.cast_mul]; exact dvd_mul_right _ _)

theorem admissible_iff (hq : 0 < q) (hq' : 0 < q')
    (hr : (R:ℤ)<s.r ∨ s.r < -(R:ℤ)) (hb : s.b = k*j) (hB : s.B = k*j')
    (hv : s.v ∣ s.B) :
    (admissible R (s.r,n,k) j q ∧ admissible R (s.r,n,k) j' q') ↔
    ((n:ℤ) = s.n q ∧ (q':ℤ) = q+s.δ ∧ IsCoprime (s.n q) (s.c:ℤ)) := by
  have hr' : s.r ≠ 0 := by omega
  have e₁ : (s.b:ℤ) = k*j := by rw [hb,Nat.cast_mul]
  have e₂ : (s.B:ℤ) = k*j' := by rw [hB,Nat.cast_mul]
  have hd : (s.B:ℤ) ∣ (s.c:ℤ) := by rw [c,s.common,Nat.cast_mul]; exact dvd_mul_right _ _
  constructor
  · rintro ⟨⟨ha,he,_⟩,⟨ha',he',_⟩⟩
    have h : (n:ℤ) = s.n q := by rw [Lane.n,e₁];exact he
    have h' : (n:ℤ) = s.B+s.r*q' := by rw [e₂];exact he'
    refine ⟨h,mul_left_cancel₀ hr' (by linarith [s.right_eq q]),?_⟩
    rw [← h,c,Nat.cast_mul]
    exact ((unit_equiv23 hq h s.cp_left).mp ha).mul_right
      (((unit_equiv23 hq' h' s.right_unit.symm).mp ha').of_isCoprime_of_dvd_right
        (by exact_mod_cast hv))
  · rintro ⟨he,he',hc⟩
    have h₁ : (n:ℤ) = k*j+s.r*q := by rw [he,Lane.n,e₁]
    have h₂ : (n:ℤ) = s.B+s.r*q' := by rw [he,he',s.right_eq]
    rw [← he] at hc
    exact ⟨⟨(unit_equiv23 hq he s.cp_left).mpr (hc.of_isCoprime_of_dvd_right
      (by rw [c,Nat.cast_mul]; exact dvd_mul_right _ _)),h₁,far_choice23 hq hr h₁⟩,
      ⟨(unit_equiv23 hq' h₂ s.right_unit.symm).mpr (hc.of_isCoprime_of_dvd_right hd),
        e₂ ▸ h₂,far_choice23 hq' hr (by rw [← e₂]; exact h₂)⟩⟩
end Lane
end MX19
