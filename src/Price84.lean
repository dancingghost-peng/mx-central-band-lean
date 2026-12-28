import Cover84
import Budget84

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

def ratio (H : ℕ) (e : Ax) (δ : Bool) (d : ℕ) := ((ns e δ).n:ℝ)/(Qs d).n
def price (H : ℕ) (e : Ax) (δ : Bool) (d : ℕ) := cap H (m0 e) (ns e δ).n (Qs d).n

theorem rpos (H : ℕ) (e : Ax) (δ : Bool) (d : ℕ) : 0≤ratio H e δ d := by
  unfold ratio;positivity

open MX53 (fee Room arithmetic)
theorem fee_le (a : Room H) (hh : logScale H ^400 ≤ ratio H e δ d)
    {R : ℕ} (hr : R ≤ radius H e δ d) : fee H R ≤ price H e δ d := by
  have hl := a.pos
  have hu : (R:ℝ) ≤ ratio H e δ d/logScale H^400 := by
    unfold ratio
    rw [div_div]
    exact (Nat.cast_le.mpr hr).trans (Nat.floor_le (by positivity))
  have ht : (2*(R:ℝ)+1)*logScale H ^400 ≤ 3*ratio H e δ d := by
    linarith [(le_div_iff₀ (pow_pos hl 400)).mp hu]
  have hb : 3*MX53.B^2 ≤ logScale H := by linarith [a.mul,sq_nonneg MX53.B]
  have hu := arithmetic a
  have hp := zero_le_one.trans MX53.bp
  unfold price cap fee
  change _ ≤ (H:ℝ)*ratio H e δ d / logScale H^390
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (logScale H)^10)
  calc
    _ ≤ (MX53.B*(2*(R:ℝ)+1)) * (MX53.B * ((H:ℝ)*(logScale H)^9)) * (logScale H)^390 * (logScale H)^10 := by gcongr
    _ = (H:ℝ)*(logScale H)^9 * MX53.B^2 * ((2*(R:ℝ)+1)*(logScale H)^400) := by ring
    _ ≤ (H:ℝ)*(logScale H)^9 * MX53.B^2 * (3*ratio H e δ d) := by gcongr
    _ = (H:ℝ)*ratio H e δ d*(logScale H)^9 * (3*MX53.B^2) := by ring
    _ ≤ (H:ℝ)*ratio H e δ d*(logScale H)^9 * logScale H := by have := rpos H e δ d;gcongr
    _ = _ := by ring


end MX84

