import Pole80
import JoinPhase19
import Short65
open Finset Filter
noncomputable section
namespace MX80
open MX Real MX79
open ArithmeticFunction
open MX53 (tau tn)
open MX76 (U Env slack76 environs)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
variable {H X M N m n p q r g t a b l u i j d : ℕ}
variable {P Q S : Finset ℕ} {G A B : ℝ} {c f : ℕ → ℝ}

open scoped FourierTransform
variable {v z : ℕ}

def left (q d : ℕ) := q / q.gcd d
def right (q d : ℕ) := d / q.gcd d
def gap (q d p r : ℕ) := ((p:ℤ) - r)/(q.gcd d:ℤ)
def inverse (q d p r : ℕ) := Nat.gcdA (r*left q d) (p*right q d)

theorem cop (hq : 0<q) (hd : 0<d) (hp : p.Coprime q) (hr : r.Coprime d)
    (hpr : r.Coprime p) : (r*left q d).Coprime (p*right q d) := by
  have hg := Nat.gcd_pos_of_pos_left d hq
  have hx : left q d ∣ q := Nat.div_dvd_of_dvd (Nat.gcd_dvd_left q d)
  have hy : right q d ∣ d := Nat.div_dvd_of_dvd (Nat.gcd_dvd_right q d)
  rw [Nat.coprime_mul_iff_left,Nat.coprime_mul_iff_right,Nat.coprime_mul_iff_right]
  exact ⟨⟨hpr,hr.of_dvd_right hy⟩,⟨(hp.of_dvd_right hx).symm,Nat.coprime_div_gcd_div_gcd hg⟩⟩

theorem inv_dvd (hq : 0<q) (hd : 0<d) (hp : p.Coprime q) (hr : r.Coprime d)
    (hpr : r.Coprime p) :
    (p:ℤ)*right q d ∣ (r:ℤ)*left q d*inverse q d p r-1 := by
  have h := Nat.gcd_eq_gcd_ab (r*left q d) (p*right q d)
  rw [(cop hq hd hp hr hpr).gcd_eq_one] at h
  push_cast at h
  refine ⟨-Nat.gcdB (r*left q d) (p*right q d),?_⟩
  unfold inverse
  linear_combination -h

theorem params (hq : 0<q) (hd : 0<d) :
    0 < q.gcd d ∧ 0 < left q d ∧ 0 < right q d ∧
    q = q.gcd d * left q d ∧ d = q.gcd d * right q d ∧
    q.lcm d = q * right q d := by
  have hg := Nat.gcd_pos_of_pos_left d hq
  have h₁ : q = q.gcd d * left q d := (Nat.mul_div_cancel' (Nat.gcd_dvd_left q d)).symm
  have h₂ : d = q.gcd d * right q d := (Nat.mul_div_cancel' (Nat.gcd_dvd_right q d)).symm
  refine ⟨hg,Nat.div_pos (Nat.le_of_dvd hq (Nat.gcd_dvd_left ..)) hg,Nat.div_pos (Nat.le_of_dvd hd (Nat.gcd_dvd_right ..)) hg,h₁,h₂,?_⟩
  apply Nat.eq_of_mul_eq_mul_left hg
  rw [Nat.gcd_mul_lcm,mul_left_comm,←h₂]

theorem int_turn {q d g u v z p r X A a : ℤ} (hg : g ≠ 0)
    (h₁ : q=g*u) (h₂ : d=g*v) (h₃ : p-r=g*A)
    (hp : q ∣ z*p-X) (hr : d ∣ z*r-X) (hi : p*v ∣ r*u*a-1) :
    ∃ k : ℤ, z*p = X + q*(X*A*a+p*v*k) := by
  obtain ⟨s,hs⟩ := hp
  obtain ⟨t,ht⟩ := hr
  obtain ⟨w,hw⟩ := hi
  rw [h₁] at hs
  rw [h₂] at ht
  have he : r*u*s-X*A = p*v*t := by
    apply mul_left_cancel₀ hg
    linear_combination -r*hs + p*ht + X*h₃
  have hh : s = X*A*a + p*v*(t*a-s*w) := by
    linear_combination a*he - s*hw
  exact ⟨t*a-s*w,by rw [←hh,h₁];linear_combination hs⟩

end MX80

