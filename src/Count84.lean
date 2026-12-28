import Scales84

open Finset Filter
noncomputable section
namespace MX84
open MX Real MX83
open MX19
open MX48 (Ax moduli bands band Qs low tile oriented Perm cut rough)
open MX77 (m0 breadth)
open MX55 (size)
open scoped FourierTransform ComplexConjugate Classical
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 20000
variable {H X M N m n p q r g t a b k s w v l u i j d W : ℕ}
variable {P Q S : Finset ℕ} {G A B U : ℝ}
variable {e : Ax} {y x : Four} {δ : Bool} {hw : 0<W} {κ : Key}

theorem live_large {z : Two} (hz : z ∈ (cell H X e δ l hw κ).image inn) :
    1 < times z ∧ (times z).Coprime X ∧ rough (cut H) (times z) := by
  obtain ⟨hn,hp,hx⟩ := live hz
  obtain ⟨ha,_,_,hb⟩ := k_limits (mem_filter.mp hn).1
  have hc := (mem_filter.mp hp).2.1
  exact ⟨hc.trans_le (Nat.le_mul_of_pos_left _ ha),hx,
    MX53.rough_prod hb (mem_filter.mp hp).2.2⟩

theorem few_inner (hr : MX53.Room H) (hs : size3 e δ ≤ H)
    {z : Two} (hz : z ∈ (cell H X e δ l hw κ).image inn) :
    MX53.tau (times z) ≤ MX53.B := by
  obtain ⟨ha,_,hb⟩ := live_large hz
  have hc : (ns e δ).n ≤ H := (Nat.le_mul_of_pos_left _ (mp e)).trans hs
  have hm := (mem_Icc.mp (inner_span hz).1.1).2.trans (Nat.mul_le_mul_left _ hc)
  have hh : 10 ≤ H := by exact_mod_cast (MX54.high_room hr).2.1
  have h₃ : times z ≤ H^3 := hm.trans (by rw [pow_succ];exact Nat.mul_le_mul_right H (by nlinarith))
  exact MX53.few (by exact_mod_cast (show 1 < H from hr.big)) (Nat.zero_lt_one.trans ha) h₃ hb

theorem mult_bound (hr : MX53.Room H) (hs : size3 e δ ≤ H)
    (X l : ℕ) (hw : 0<W) (κ : Key) :
    (MX48.mult (cell H X e δ l hw κ):ℝ) ≤ MX53.B := by
  apply Nat.le_floor_iff (zero_le_one.trans MX53.bp) |>.mp
  apply Finset.sup_le
  intro n hn
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hn
  have h := (live_large ha).1
  apply Nat.le_floor
  exact (Nat.cast_le.mpr ((MX50.pairs _ (times a)).resolve_right (by omega))).trans
    (few_inner hr hs ha)

end MX84

