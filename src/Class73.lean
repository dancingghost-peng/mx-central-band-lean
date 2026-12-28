import Triangle73
import Diag73
open Finset Filter
noncomputable section
namespace MX73
open MX MX19 MX19.Estimate 
open MX48 (moduli bands band oriented Perm undo preserve invert tile low cut rough)
open MX55 (active55 tileSum highTile activeTags size routeB routeT routeW sorted55 perm55)
open MX71 (fits hasSingle)
open scoped FourierTransform Classical
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
variable {H d X q n k j c t : ℕ} {e : MX48.Ax} {x : Four}

open MX72 (keep D centralTags pack okP err)
open MX53 (Room tau tn)
open Real
variable {P V Q : Finset ℕ} {v w : ℕ} {B : ℝ}

namespace Shift
variable {A : Finset ℕ} {M N p r : ℕ}


variable {m i j y : ℕ}

def ind (w m c : ℕ) : ℂ := if Nat.ModEq w m c then 1 else 0
def dev (X d p n m : ℕ) := ind (d*p) (m*n) X - ind d (m*n) X / (p:ℂ)
def solve (w n X : ℕ) := ((X:ZMod w)*(n:ZMod w)⁻¹).val

theorem solution (hw : 0 < w) (hn : n.Coprime w) (X : ℕ) :
    Nat.ModEq w (solve w n X*n) X := by
  let _ : NeZero w := ⟨hw.ne'⟩
  rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_mul,solve,ZMod.natCast_zmod_val,
    mul_assoc,mul_comm _ (n:ZMod w),ZMod.coe_mul_inv_eq_one n hn,mul_one]

theorem same (hn : n.Coprime w) (h : Nat.ModEq w (y*n) X) (m : ℕ) :
    ind w (m*n) X = ind w m y := by
  have he : Nat.ModEq w (m*n) X ↔ Nat.ModEq w m y :=
    ⟨fun g => Nat.ModEq.cancel_right_of_coprime hn.symm (g.trans h.symm),
    fun g => (g.mul_right n).trans h⟩
  simp only [ind,he]

theorem lift_pair (hd : 0 < d) (hp : 0 < p) (hr : 0 < r)
    (ha : (d*p).Coprime r) (hi : i.Coprime (d*p)) (hj : j.Coprime r)
    (hu : Nat.ModEq d i j) (X : ℕ) :
    ∃ y : ℕ, Nat.ModEq (d*p) (y*i) X ∧ Nat.ModEq (d*r) (y*j) X := by
  let z := Nat.chineseRemainder ha (solve (d*p) i X) (solve r j X)
  have h1 : Nat.ModEq (d*p) (z.val*i) X :=
    (z.prop.1.mul_right i).trans (solution (Nat.mul_pos hd hp) hi X)
  have h2 : Nat.ModEq d (z.val*j) X :=
    (hu.symm.mul_left _).trans (h1.of_dvd (dvd_mul_right _ _))
  have h3 : Nat.ModEq r (z.val*j) X := (z.prop.2.mul_right j).trans (solution hr hj X)
  exact ⟨z.val,h1,(Nat.modEq_and_modEq_iff_modEq_mul
    (Nat.coprime_mul_iff_left.mp ha).1).mp ⟨h2,h3⟩⟩

theorem both (ha : (d*p).Coprime r) (m y : ℕ) :
    ind (d*p) m y * ind (d*r) m y = ind (d*p*r) m y := by
  have h1 : Nat.ModEq (d*p) m y ∧ Nat.ModEq (d*r) m y ↔ Nat.ModEq (d*p*r) m y := by
    rw [← Nat.modEq_and_modEq_iff_modEq_mul ha,← Nat.modEq_and_modEq_iff_modEq_mul
      (Nat.coprime_mul_iff_left.mp ha).1]
    exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,h.1.of_dvd (dvd_mul_right ..),h.2⟩⟩
  simp only [ind,←h1]
  split_ifs <;> simp_all

theorem down (d p m y : ℕ) : ind (d*p) m y * ind d m y = ind (d*p) m y := by
  by_cases h : Nat.ModEq (d*p) m y
  · simp [ind,h,h.of_dvd (dvd_mul_right d p)]
  simp [ind,h]

theorem interaction (ha : (d*p).Coprime r)
    (hi : i.Coprime (d*p)) (hj : j.Coprime (d*r))
    (h1 : Nat.ModEq (d*p) (y*i) X) (h2 : Nat.ModEq (d*r) (y*j) X) (m : ℕ) :
    dev X d p i m * dev X d r j m =
    ind (d*p*r) m y - ind (d*p) m y / r - ind (d*r) m y / p +
      ind d m y / ((p:ℂ)*r) := by
  rw [dev,dev,same hi h1,same hj h2,
    same (Nat.coprime_mul_iff_right.mp hi).1 (h1.of_dvd (dvd_mul_right ..)),
    same (Nat.coprime_mul_iff_right.mp hj).1 (h2.of_dvd (dvd_mul_right ..))]
  have he : ind d m y * ind d m y = ind d m y := by unfold ind;split <;> simp
  rw [sub_mul,mul_sub,mul_sub,both ha,←mul_div_assoc,down,div_mul_eq_mul_div,
    mul_comm (ind d m y),down,div_mul_div_comm,he]
  ring
end Shift
end MX73
