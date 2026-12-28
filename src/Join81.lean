import Expand81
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

def amp (T : MX18.Test) (X q d : ℕ) (x : Trip) :=
  (((q.lcm d:ℝ):ℂ)⁻¹ * 𝓕 T.f (x.2.2/(q.lcm d:ℝ))) *
    (𝐞 ((x.2.2:ℝ)*X/(x.1*(q.lcm d:ℝ))):ℂ)
def angle (X q d : ℕ) (x : Trip) : ℝ :=
  (x.2.2:ℝ)*X*gap q d x.1 x.2.1*inverse q d x.1 x.2.1/(x.1*right q d:ℝ)
def spin (X q d : ℕ) (x y : Trip) :=
  (𝐞 ((X:ℝ)*delta81 q d x y * jointInv q d x.1 x.2.1 y.1 y.2.1 /
      (x.1*y.1*right q d:ℝ)):ℂ)
def wavePair (T : MX18.Test) (X q d : ℕ) (z : Trip × Trip) :=
  (amp T X q d z.1 * conj (amp T X q d z.2) * spin X q d z.1 z.2).re

theorem difference (a b : ℝ) : (𝐞 a:ℂ) * conj (𝐞 b:ℂ) = (𝐞 (a-b):ℂ) := by
  rw [sub_eq_add_neg,AddChar.map_add_eq_mul,Circle.coe_mul,
    AddChar.map_neg_eq_inv,Circle.coe_inv_eq_conj]

theorem factor (T : MX18.Test) (X q d : ℕ) (x : Trip) :
    coeff T X q d x = amp T X q d x * (𝐞 (angle X q d x):ℂ) := by
  rw [coeff,waves,amp,angle,←mul_assoc]

theorem join (T : MX18.Test) (hq : 0<q) (hd : 0<d) {x y : Trip}
    (hx : Row X N b q d S U x) (hy : Row X N b q d S U y) :
    interaction T X q d (x,y) = wavePair T X q d (x,y) := by
  have h : (𝐞 (angle X q d x-angle X q d y):ℂ) = spin X q d x y :=
    paired hq hd hx.rb hy.rb x.2.2 y.2.2
  simp only [interaction,wavePair,factor,map_mul]
  rw [mul_mul_mul_comm,difference,h]

def active (T : MX18.Test) (X N b q d : ℕ) (S : Finset ℕ) (U : ℝ) :=
  ∑ z ∈ other X N b q d S U, wavePair T X q d z
theorem join_cell (T : MX18.Test) (X N b : ℕ) (hq : 0<q) (hd : 0<d)
    (S : Finset ℕ) (U : ℝ) :
    ‖fullCell T X N b q d S U‖^2 =
      MX81.diag T X N b q d S U + active T X N b q d S U := by
  rw [split_cell,active]
  congr 1
  apply sum_congr rfl
  rintro ⟨x,y⟩ he
  obtain ⟨ha,hb⟩ := mem_product.mp (mem_filter.mp he).1
  exact join T hq hd (row_iff.mp ha) (row_iff.mp hb)

end MX81

