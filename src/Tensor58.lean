import Eis58
import Old58
import Cusp58
open Finset Filter
noncomputable section
namespace MX58
open MX MX18 MX19 MX19.Estimate MX19.Estimate.Spec MX19.Family
open scoped FourierTransform ContDiff Classical
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 14000
open Real

variable {q R P A b M k s N Y B W : ℕ} {D : Finset ℕ} {Z : ℝ}

variable {S I : Finset ℕ} {T L F η V : ℝ} {v u : ℕ → ℂ}
def col2 (I : Finset ℕ) (a : ℕ → ℕ → ℂ) (D : Finset ℕ) (A : ℕ) (v : ℕ → ℂ) :=
  ∑ i ∈ I, ‖∑ d ∈ D, v d * a i (A*d)‖^2
def tensor (I : Finset ℕ) (h : ℕ → ℂ) (a b : ℕ → ℕ → ℂ) (m n : ℕ) :=
  ∑ i ∈ I, h i * (a i m * star (b i n))
def shape (P : ℕ) (Z : ℝ) (D : Finset ℕ) (v : ℕ → ℂ) := (1+Z/P)*energy D v
theorem shape_nn (P : ℕ) (hz : 0 < Z) (D : Finset ℕ) (v : ℕ → ℂ) :
    0 ≤ shape P Z D v := by have := energy_nn D v; unfold shape; positivity

theorem tensor_bound (a b : ℕ → ℕ → ℂ) (h : ℕ → ℂ) {x y : ℝ} (hv : 0 ≤ V)
    (hh : ∀ i ∈ I, ‖h i‖ ≤ V) (ha : col2 I a D A v ≤ x) (hb : col2 I b S 1 u ≤ y) :
    ‖contract D S A v u (tensor I h a b)‖ ≤ V * √(x*y) := by
  let g := fun i => ∑ d ∈ D, v d*a i (A*d)
  let j := fun i => ∑ l ∈ S, u l*b i (1*l)
  have e : contract D S A v u (tensor I h a b) =
      ∑ i ∈ I, h i * (g i * star (j i)) := by
    simp only [contract,tensor,mul_sum]
    conv_lhs => enter [2,d]; rw [sum_comm]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    simp only [g,j,star_sum,sum_mul,mul_sum,star_mul,one_mul]
    rw [sum_comm (s:=S)]
    apply sum_congr rfl
    intro d _
    apply sum_congr rfl
    intro l _
    ring
  rw [e]
  apply (norm_sum_le ..).trans
  apply le_trans (b:=V*∑ i ∈ I, ‖g i‖*‖j i‖)
  · rw [mul_sum]
    exact sum_le_sum fun i hi => by
      rw [norm_mul,norm_mul,norm_star]
      exact mul_le_mul_of_nonneg_right (hh i hi) (by positivity)
  apply mul_le_mul_of_nonneg_left _ hv
  apply Real.le_sqrt_of_sq_le
  apply (sum_mul_sq_le_sq_mul_sq I (fun i => ‖g i‖) (fun i => ‖j i‖)).trans
  have hx : 0 ≤ x := (show 0 ≤ col2 I a D A v by unfold col2;positivity).trans ha
  exact mul_le_mul ha hb (by positivity) hx

def Ortho (I : Finset ℕ) (r : ℕ → ℕ → ℂ) :=
  ∀ j ∈ I, ∀ k ∈ I, ∑ i ∈ I, r i j * star (r i k) = if j=k then 1 else 0

def rotate (I : Finset ℕ) (r a : ℕ → ℕ → ℂ) (i n : ℕ) :=
  ∑ j ∈ I, r i j*a j n
theorem isometry {r : ℕ → ℕ → ℂ} (hr : Ortho I r) (g : ℕ → ℂ) :
    ∑ i ∈ I, ‖∑ j ∈ I, r i j*g j‖^2 = ∑ j ∈ I, ‖g j‖^2 := by
  have sq (z : ℂ) : ((‖z‖^2:ℝ):ℂ) = z * star z := by
    rw [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum,sq,star_sum,sum_mul,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j hj
  rw [sum_comm]
  have e (k : ℕ) (hk : k ∈ I) :
      (∑ i ∈ I, r i k*g k*star (r i j*g j)) =
      if j=k then g j*star (g j) else 0 := by
    calc
      _ = (∑ i ∈ I, r i k * star (r i j))*(g k*star (g j)) := by
        rw [sum_mul]
        apply sum_congr rfl
        intros;rw [star_mul];ring
      _ = _ := by rw [hr _ hk _ hj];split <;> simp_all [eq_comm]
  rw [sum_congr rfl e,sum_ite_eq,if_pos hj]

theorem rotate_column {r : ℕ → ℕ → ℂ} (hr : Ortho I r) (a : ℕ → ℕ → ℂ) :
    col2 I (rotate I r a) S 1 u = col2 I a S 1 u := by
  unfold col2
  rw [←isometry hr (fun j => ∑ n ∈ S, u n*a j (1*n))]
  apply sum_congr rfl
  intro i _
  congr 2
  simp only [rotate,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intros;ring

theorem product_scale {m x y : ℝ} (hm : 0 ≤ m)  :
    √(m*x*(m*y)) = m*√(x*y) := by
  rw [show m*x*(m*y)=m^2*(x*y) by ring,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hm]

end MX58
