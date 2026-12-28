import End53
import Paper53
import Mathlib.NumberTheory.MulChar.Lemmas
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
abbrev Ch (q : ℕ) := DirichletCharacter ℂ q
variable {q : ℕ} {C : Finset Four}

theorem unit_card (q : ℕ) : (units q).card = q.totient := by
  rw [Nat.totient_eq_card_coprime]
  unfold units
  simp only [Nat.coprime_comm (n:=q)]

def wave (C : Finset Four) {q : ℕ} (χ : Ch q) := ∑ x ∈ C.image inn, χ (times x)

theorem cpp (n q : ℕ) : (n%q).Coprime q ↔ n.Coprime q := by
  simp only [←ZMod.isUnit_iff_coprime,ZMod.natCast_mod]

theorem project {A : Type} [AddCommMonoid A] (C : Finset Four) (hq : 0 < q) (f : ℕ → A) :
    ∑ y ∈ units q, (hits C q y).card • f y =
    ∑ a ∈ C.image inn, if (times a).Coprime q then f (times a % q) else 0 := by
  rw [←sum_filter,←sum_fiberwise_of_maps_to (t:=units q) (g:=fun a => times a%q)
    (fun a ha => mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hq),
      (cpp _ _).mpr (mem_filter.mp ha).2⟩)]
  apply sum_congr rfl
  intro y hy
  rw [hits,Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp hy).1)]
  rw [filter_filter]
  have hh : ((C.image inn).filter fun a => (times a).Coprime q ∧ times a % q = y) =
      ((C.image inn).filter fun a => times a % q = y) := by
    ext a
    simp only [mem_filter]
    exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,(cpp _ _).mp
      (h.2.symm ▸ (mem_filter.mp hy).2),h.2⟩⟩
  rw [hh,← sum_const]
  exact sum_congr rfl fun a ha => congrArg f (mem_filter.mp ha).2.symm

theorem wave_eq (C : Finset Four) (hq : 0 < q) (χ : Ch q) :
    wave C χ = ∑ y ∈ units q, ((hits C q y).card:ℂ) * χ y := by
  simp only [←nsmul_eq_mul,project C hq (fun y => χ y)]
  unfold wave
  apply sum_congr rfl
  intro a _
  split
  · rw [ZMod.natCast_mod]
  · exact χ.map_nonunit (mt (ZMod.isUnit_iff_coprime ..).mp (by assumption))

theorem total_hits (C : Finset Four) (hq : 0 < q) :
    ∑ y ∈ units q, ((hits C q y).card:ℝ) = center C q*q.totient := by
  have ht : (q.totient:ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hq).ne'
  have h := project C hq (fun _ => (1:ℝ))
  simp only [nsmul_eq_mul,mul_one] at h
  rw [h,MX19.center,sum_mul]
  apply sum_congr rfl
  intro a _
  split <;> simp [ht]

theorem unit_orth [NeZero q] {y z : ℕ} (hy : y ∈ units q) (hz : z ∈ units q) :
    ∑ χ : Ch q, (starRingEnd ℂ) (χ y) * χ z = if y=z then (q.totient:ℂ) else 0 := by
  have hu := (ZMod.isUnit_iff_coprime ..).mpr (mem_filter.mp hy).2
  have he (χ : Ch q) : (starRingEnd ℂ) (χ y) = χ (y:ZMod q)⁻¹ := by
    change star (χ y) = _
    rw [MulChar.star_apply',MulChar.inv_apply,← hu.unit_spec,Ring.inverse_unit,ZMod.inv_coe_unit]
  simp only [he,sum_char_inv_mul_char_eq ℂ hu]
  simp only [ZMod.natCast_eq_natCast_iff,Nat.ModEq,Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp hy).1),
    Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp hz).1)]

end MX54
