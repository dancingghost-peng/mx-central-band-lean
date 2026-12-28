import Variance54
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
variable {d q v : ℕ}
def prim (d : ℕ) := (univ : Finset (Ch d)).filter fun χ => χ.IsPrimitive
def value (C : Finset Four) (v : ℕ) {d : ℕ} (χ : Ch d) :=
  ∑ x ∈ C.image inn, if (times x).Coprime v then χ (times x) else (0:ℂ)
def packet (C : Finset Four) (v d : ℕ) :=
  (d:ℝ)/d.totient * ∑ χ ∈ prim d, ‖value C v χ‖^2
theorem packet_nn (C : Finset Four) (v d : ℕ) : 0 ≤ packet C v d := by
  unfold packet
  positivity

theorem lifted (C : Finset Four) (e : q=d*v) (hd : d ∣ q) (χ : Ch d) :
    wave C (changeLevel hd χ) = value C v χ := by
  unfold wave value
  apply sum_congr rfl
  intro x _
  by_cases hx : (times x).Coprime q
  · rw [if_pos (hx.of_dvd_right (show v ∣ q by rw [e];exact dvd_mul_left ..))]
    have hu := (ZMod.isUnit_iff_coprime ..).mpr hx
    rw [←hu.unit_spec,changeLevel_eq_cast_of_dvd,hu.unit_spec,ZMod.cast_natCast hd]
  rw [MulChar.map_nonunit _ (mt (ZMod.isUnit_iff_coprime ..).mp hx)]
  split
  · rename_i h
    exact (χ.map_nonunit (mt (ZMod.isUnit_iff_coprime ..).mp
      (fun hc => hx (e.symm ▸ Nat.coprime_mul_iff_right.mpr ⟨hc,h⟩)))).symm
  rfl

theorem primitive_bound (C : Finset Four) (hq : 0 < q) (e : q=d*v) :
    (∑ χ ∈ ((univ : Finset (Ch q)).erase 1).filter (fun χ => χ.conductor = d),
      ‖wave C χ‖^2) ≤ ∑ χ ∈ prim d, ‖value C v χ‖^2 := by
  have hd : d ∣ q := by rw [e];exact dvd_mul_right ..
  let S := (univ : Finset (Ch d)).filter fun χ => χ.IsPrimitive
  have hu : ((univ : Finset (Ch q)).erase 1).filter (fun χ => χ.conductor = d)
      ⊆ S.image (changeLevel hd) := by
    intro χ h
    have he := (mem_filter.mp h).2
    clear e h
    subst d
    exact mem_image.mpr ⟨_,mem_filter.mpr ⟨mem_univ _,χ.primitiveCharacter_isPrimitive⟩,
      χ.changeLevel_primitiveCharacter⟩
  have : NeZero q := ⟨hq.ne'⟩
  apply (sum_le_sum_of_subset_of_nonneg hu (fun _ _ _ => sq_nonneg _)).trans
  rw [sum_image (changeLevel_injective hd).injOn]
  apply sum_le_sum
  intro χ _
  rw [lifted C e]

end MX54
