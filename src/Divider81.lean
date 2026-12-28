import Key81
import Spacing81
open Finset Filter
noncomputable section
namespace MX81
open MX Real MX79
open MX80
open scoped FourierTransform ComplexConjugate
open MX53 (tau tn)
open MX76 (Env slack76 environs)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
variable {H X M N m n p q r g t a b k s w v l u i j d : ℕ}
variable {P Q S : Finset ℕ} {G A B U : ℝ} {c f : ℕ → ℝ}
variable {x y x' y' : Trip} {z z' : Trip × Trip} {D : Finset (Trip × Trip)}

theorem peel {u v j : ℕ} (hu : 0<u) (he : u ∣ j*v) :
    u/u.gcd v ∣ j := by
  have hp := Nat.gcd_pos_of_pos_left v hu
  apply (Nat.coprime_div_gcd_div_gcd hp).dvd_of_dvd_mul_right
  obtain ⟨c,hc⟩ := he
  refine ⟨c,?_⟩
  apply Nat.eq_of_mul_eq_mul_left hp
  rw [mul_left_comm,Nat.mul_div_cancel' (Nat.gcd_dvd_right u v),←mul_assoc,
    Nat.mul_div_cancel' (Nat.gcd_dvd_left u v),hc]

def diff (p r : ℕ) := ((p:ℤ)-r).natAbs
def modGap (m p r : ℕ) := m / m.gcd (diff p r)

theorem shift_b {j : ℕ} (hm : 0<m) (hm' : m ∣ X^j)
    (h : Pair X N b q d S U z) (_h' : Pair X N b q d S U z')
    (hp : z.1.1=z'.1.1) (hr : z.1.2.1=z'.1.2.1) (hy : z.2=z'.2)
    (ht : (m:ℤ) ∣ delta81 q d z.1 z.2) (ht' : (m:ℤ) ∣ delta81 q d z'.1 z'.2) :
    (modGap m z.1.1 z.1.2.1:ℤ) ∣ z.1.2.2-z'.1.2.2 := by
  have hx (a b' : ℕ) (hh : a ∈ usable X b' N b) : m.Coprime a := by
    rw [usable_eq] at hh
    have hc : a.Coprime X := (mem_filter.mp (mem_filter.mp hh).1).2
    exact (hc.pow_right j |>.of_dvd_right hm').symm
  have hi := dvd_sub ht ht'
  rw [linear_det,linear_det] at hi
  have he : axes z'=axes z := by simp [axes,←hp,←hr,←hy]
  rw [he,←hy,sub_sub_sub_cancel_right,←sub_mul] at hi
  simp only [←Int.natAbs_dvd_natAbs,Int.natAbs_natCast,Int.natAbs_mul,alpha,axes] at hi
  rw [←Int.natAbs_dvd_natAbs,Int.natAbs_natCast,modGap]
  apply peel hm
  have hh := (hx _ _ h.r.rb.b').dvd_of_dvd_mul_right
    (show m ∣ ((z.1.2.2-z'.1.2.2).natAbs* (gap q d z.1.1 z.1.2.1).natAbs*z.2.1)*z.2.2.1 by
      simpa only [mul_assoc] using hi)
  have ht'' := (hx _ _ h.r.rb.a).dvd_of_dvd_mul_right hh
  rw [diff,id_gap h.l.eq,Int.natAbs_mul,mul_left_comm]
  exact dvd_mul_of_dvd_right ht'' _

theorem step_price (hm : 0<m) (U : ℝ) (p r : ℕ) :
    0 < modGap m p r ∧ 2*U/modGap m p r = 2*U*(m.gcd (diff p r):ℝ)/m := by
  have ha := Nat.gcd_pos_of_pos_left (diff p r) hm
  have hd := Nat.gcd_dvd_left m (diff p r)
  refine ⟨Nat.div_pos (Nat.le_of_dvd hm hd) ha,?_⟩
  rw [modGap,Nat.cast_div hd (by positivity)]
  field_simp

end MX81

