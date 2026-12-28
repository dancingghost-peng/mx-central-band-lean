import Positive26
open Finset
open MeasureTheory Real FourierTransform
open scoped FourierTransform ContDiff
noncomputable section
namespace MX19
set_option autoImplicit false
set_option maxHeartbeats 2200000
open MX18
open Filter
open MX
open scoped Classical
namespace Estimate

namespace Spec

variable {q : ℕ}
def flipUnit (u : UnitIndex q) : UnitIndex q where
  c := u.c
  z := u.inv % (u.c:ℤ)
  hc := u.hc
  level_dvd := u.level_dvd
  low := Int.emod_nonneg _ (by have := u.hc;omega)
  high := Int.emod_lt_of_pos _ (by exact_mod_cast u.hc)
  unit := ⟨u.z,by
    have he : u.inv % (u.c:ℤ) ≡ u.inv [ZMOD (u.c:ℤ)] := by
      change u.inv % (u.c:ℤ) % _ = _
      rw [Int.emod_emod]
    exact (he.mul_right _).trans (by rw [mul_comm];exact u.unit_inv)⟩

theorem flip_inv (u : UnitIndex q) : (flipUnit u).inv ≡ u.z [ZMOD (u.c:ℤ)] := by
  have h : u.inv % (u.c:ℤ) ≡ u.inv [ZMOD (u.c:ℤ)] := by
    change u.inv % (u.c:ℤ) % _ = _
    rw [Int.emod_emod]
  have hi : u.inv * (flipUnit u).inv ≡ 1 [ZMOD (u.c:ℤ)] :=
    (h.symm.mul_right _).trans (flipUnit u).unit_inv
  calc
    (flipUnit u).inv ≡ (u.z*u.inv)*(flipUnit u).inv [ZMOD (u.c:ℤ)] := by
      simpa only [one_mul] using u.unit_inv.symm.mul_right (flipUnit u).inv
    _ ≡ u.z [ZMOD (u.c:ℤ)] := by simpa only [mul_assoc,mul_one] using hi.mul_left u.z

def flipEquiv (q : ℕ) : UnitIndex q ≃ UnitIndex q :=
  Function.Involutive.toPerm (f:=flipUnit) (by
    intro u
    apply UnitIndex.ext
    · rfl
    exact (show (flipUnit u).inv % (u.c:ℤ) = u.z % (u.c:ℤ) from flip_inv u).trans
      (Int.emod_eq_of_lt u.low u.high))

theorem phase_mod {c : ℕ} (hc : 0 < c) (x : ℕ) {a b : ℤ}
    (h : a ≡ b [ZMOD (c:ℤ)]) :
    (𝐞 ((x:ℝ)*a/c):ℂ) = (𝐞 ((x:ℝ)*b/c):ℂ) := by
  obtain ⟨v,hv⟩ := Int.modEq_iff_add_fac.mp h
  have hr : (0:ℝ) < c := by exact_mod_cast hc
  rw [hv]
  push_cast
  rw [show (x:ℝ)*(a+c*v)/c = (x:ℝ)*a/c + (↑((x:ℤ)*v):ℝ) by
        push_cast;field_simp,character_period]

theorem symmetric (H : ℝ → ℂ) (m n : ℕ) : sumEntry q H m n = sumEntry q H n m := by
  rw [sumEntry,sumEntry,← (flipEquiv q).tsum_eq (geometric H n m)]
  apply tsum_congr
  intro u
  have hh : (flipUnit u).z ≡ u.inv [ZMOD (u.c:ℤ)] := by
    change u.inv % (u.c:ℤ) % _ = _
    rw [Int.emod_emod]
  change geometric H m n u = geometric H n m (flipUnit u)
  unfold geometric
  rw [show (flipUnit u).c = u.c from rfl,phase_mod u.hc n hh,
    phase_mod u.hc m (flip_inv u),add_comm (Real.log n),mul_comm (𝐞 _ : ℂ) (𝐞 _ : ℂ)]

end Spec

end Estimate
end MX19
