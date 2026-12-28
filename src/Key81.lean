import Count81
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

abbrev Duo := Trip × Trip
abbrev Key := ℕ × ℕ × ℤ
abbrev Axes := ℕ × ℕ × ℕ × ℕ
def axes (z : Duo) : Axes := (z.1.1,z.1.2.1,z.2.1,z.2.2.1)
def rank (q d : ℕ) (z : Duo) : Key :=
  (z.1.1*z.2.1,z.1.2.1*z.2.2.1,delta81 q d z.1 z.2)
def sortKey (z : Duo) : Bool × Bool := (decide (z.1.1≤z.2.1),decide (z.1.2.1≤z.2.2.1))
def twin (z : Duo) : Prop := z.1.1=z.2.1 ∧ z.1.2.1=z.2.2.1

structure Pair (X N b q d : ℕ) (S : Finset ℕ) (U : ℝ) (z : Duo) : Prop where
  l : Row X N b q d S U z.1
  r : Row X N b q d S U z.2

theorem of_pair (hz : z ∈ pairs X N b q d S U) : Pair X N b q d S U z :=
  ⟨row_iff.mp (mem_product.mp hz).1,row_iff.mp (mem_product.mp hz).2⟩

theorem sorted_prime (hp : p.Prime) (hs : s.Prime) (hr : r.Prime) (ht : t.Prime)
    (he : p*s=r*t) (ho : p≤s ↔ r≤t) : p=r ∧ s=t := by
  have hh : p ∣ r*t := by rw [←he];exact dvd_mul_right ..
  rcases hp.dvd_mul.mp hh with h|h
  · have he' := (Nat.prime_dvd_prime_iff_eq hp hr).mp h
    subst r
    exact ⟨rfl,Nat.eq_of_mul_eq_mul_left hp.pos he⟩
  have he' := (Nat.prime_dvd_prime_iff_eq hp ht).mp h
  subst t
  rw [mul_comm r p] at he
  have hu := Nat.eq_of_mul_eq_mul_left hp.pos he
  omega

theorem unique_axes (h : Pair X N b q d S U z) (h' : Pair X N b q d S U z')
    (he : rank q d z=rank q d z') (ho : sortKey z = sortKey z') :
    axes z=axes z' := by
  simp only [rank,Prod.mk.injEq] at he
  simp only [sortKey,Prod.mk.injEq,decide_eq_decide] at ho
  obtain ⟨ha,hc⟩ := sorted_prime h.l.red h.r.red h'.l.red h'.r.red he.1 ho.1
  obtain ⟨hb,hd⟩ := sorted_prime h.l.blue h.r.blue h'.l.blue h'.r.blue he.2.1 ho.2
  exact Prod.ext ha (Prod.ext hb (Prod.ext hc hd))

def alpha (q d : ℕ) (a : Axes) :=
  gap q d a.1 a.2.1 * a.2.2.1 * a.2.2.2
def beta (q d : ℕ) (a : Axes) :=
  gap q d a.2.2.1 a.2.2.2 * a.1 * a.2.1

theorem linear_det (q d : ℕ) (z : Duo) :
    delta81 q d z.1 z.2 =
      z.1.2.2*alpha q d (axes z) - z.2.2.2*beta q d (axes z) := by
  simp only [delta81,MX80.det,alpha,beta,axes];ring

theorem beta_ne (h : Pair X N b q d S U z) : beta q d (axes z) ≠ 0 := by
  have ha := h.l.red.pos
  have hb := h.l.blue.pos
  have hc := h.r.gap_ne
  simp only [beta,axes]
  exact mul_ne_zero (mul_ne_zero hc (by positivity)) (by positivity)

theorem rank_data (h : Pair X N b q d S U z)
    (ha : axes z=axes z') (hd : rank q d z=rank q d z')
    (hi : z.1.2.2=z'.1.2.2) : z=z' := by
  simp only [rank,Prod.mk.injEq] at hd
  have hh := hd.2.2
  rw [linear_det,linear_det,←ha,←hi,sub_right_inj,mul_left_inj' (beta_ne h)] at hh
  simp only [axes,Prod.mk.injEq] at ha
  exact Prod.ext (Prod.ext ha.1 (Prod.ext ha.2.1 hi))
    (Prod.ext ha.2.2.1 (Prod.ext ha.2.2.2 hh))

end MX81

