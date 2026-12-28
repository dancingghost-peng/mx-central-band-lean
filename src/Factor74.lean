import Weil74
import Mask74
open Finset Filter
noncomputable section
namespace MX74
open MX MX19 MX19.Estimate MX73.Shift
open MX54 (nearInt)
open Real
open scoped FourierTransform Classical ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 20000
variable {H d X M N p r h k U V w T : ℕ} {P : Finset ℕ}

variable {i j q y : ℕ}

def piece (d p q X h : ℕ) : ℤ := signed (d*(p*q)) h * Nat.gcdA d (p*q) * Nat.gcdA q p * X
def gate (p : ℕ) (a : ℤ) (i : ℕ) : ℂ :=
  if i.Coprime p then ec p (a*Nat.gcdA i p) else 0

theorem replace_inv (hd : 0 < d) (hi : i.Coprime d)
    (he : Nat.ModEq d (y*i) X) (a t : ℤ) :
    ec d (a*y*t) = ec d (a*t*X*Nat.gcdA i d) := by
  apply ec_eq hd
  rw [mul_right_comm, mul_assoc (a*t) (X:ℤ)]
  exact (solve_inv hi he).mul_left _

theorem split_crt (hd : 0 < d) (hp : 0 < p) (hq : 0 < q)
    (ha : (p*q).Coprime d) (hc : q.Coprime p)
    (hi : i.Coprime p) (hj : j.Coprime q) (hu : compatible d i j)
    (he : Nat.ModEq (d*p) (y*i) X) (hf : Nat.ModEq (d*q) (y*j) X) (h : ℕ) :
    E (d*(p*q)) h y =
      ec p (piece d p q X h * Nat.gcdA i p) *
      ec q (piece d q p X h * Nat.gcdA j q) *
      ec d (dual d (p*q) X h * Nat.gcdA i d) := by
  have hpq := Nat.mul_pos hp hq
  have h0 : E (d*(p*q)) h y = ec (d*(p*q)) (signed (d*(p*q)) h*y) := by
    rw [ec_eq (Nat.mul_pos hd hpq) ((sign_mod _ _).mul_right (y:ℤ))]
    unfold E ec
    rw [Int.cast_mul,Int.cast_natCast,Int.cast_natCast,mul_comm (h:ℝ)]
  rw [h0,crt hd hpq ha,crt hp hq hc,
    replace_inv hd hu.1 (he.of_dvd (dvd_mul_right d p))]
  let s := signed (d*(p*q)) h
  have g (z : ℤ) : s*y*Nat.gcdA d (p*q)*z = s*Nat.gcdA d (p*q)*y*z := by ring
  rw [g,g,replace_inv hp hi (he.of_dvd (dvd_mul_left p d)),
    replace_inv hq hj (hf.of_dvd (dvd_mul_left q d))]
  unfold piece dual
  rw [mul_comm q p,mul_comm (ec d _)]

def prod (e : ℕ × ℕ) := e.1*e.2
structure Valid (d : ℕ) (e : ℕ × ℕ) : Prop where
  one : e.1.Prime
  two : e.2.Prime
  ne : e.2 ≠ e.1
  cop : (prod e).Coprime d

def left (d X : ℕ) (e : ℕ × ℕ) (h : ℕ) := gate e.1 (piece d e.1 e.2 X h)
def right (d X : ℕ) (e : ℕ × ℕ) (h : ℕ) := gate e.2 (piece d e.2 e.1 X h)
def wave (d X : ℕ) (e : ℕ × ℕ) (h : ℕ) (u : ℕ × ℕ) :=
  if u.1.Coprime e.1 ∧ u.2.Coprime e.2 then
    E (d*prod e) h (rep X d e.1 e.2 u.1 u.2) else 0

variable {e u : ℕ × ℕ}
theorem Valid.sep (v : Valid d e) : e.2.Coprime e.1 :=
  v.two.coprime_iff_not_dvd.mpr (fun a => v.ne ((Nat.prime_dvd_prime_iff_eq v.two v.one).mp a))

theorem Valid.pos (v : Valid d e) : 0 < prod e := Nat.mul_pos v.one.pos v.two.pos

theorem wave_eq (hd : 0 < d) (v : Valid d e) (hu : compatible d u.1 u.2) (X h : ℕ) :
    wave d X e h u =
      left d X e h u.1 * right d X e h u.2 *
      ec d (dual d (prod e) X h * Nat.gcdA u.1 d) := by
  have ha := Nat.coprime_mul_iff_left.mpr
    ⟨(Nat.coprime_mul_iff_left.mp v.cop).2.symm,v.sep.symm⟩
  by_cases hi : u.1.Coprime e.1
  · by_cases hj : u.2.Coprime e.2
    · obtain ⟨hf,hg⟩ := origin X hd v.one.pos v.two.pos ha hi hj hu
      rw [wave,if_pos ⟨hi,hj⟩,left,right,gate,gate,if_pos hi,if_pos hj]
      exact split_crt hd v.one.pos v.two.pos v.cop v.sep hi hj hu hf hg h
    simp [wave,right,gate,hj]
  simp [wave,left,gate,hi]

end MX74
