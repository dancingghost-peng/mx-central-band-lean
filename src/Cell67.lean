import Series67
open Finset Filter
noncomputable section
namespace MX67
open MX MX19 MX58 MX19.Estimate MX19.Estimate.Spec
open scoped FourierTransform Classical
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 15000
variable {p c z t B W m n : ℕ} {a b sg : ℤ}

open Real
variable {P A q : ℕ}
structure Cell where
  W : ℕ
  D : Finset ℕ
  S : Finset ℕ
  Z : ℝ
  F : ℝ
  v : ℕ → ℂ
  u : ℕ → ℂ

namespace Cell
variable (x : Cell)
def lo (p : ℕ) : Cell :=
  { x with D := slice x.D p, Z := x.Z/p, v := pull x.v p }
def hi (p : ℕ) : Cell :=
  { x with W := p*x.W, S := x.S.image (p*·), F := p*x.F, u := fun l => x.u (l/p) }
def eval (A : ℕ) (T : Table) := contract x.D x.S A x.v x.u (T x.W)
def fee (P : ℕ) := MX58.budget P x.W x.Z x.F x.D x.S x.v x.u

theorem inject (hp : 0 < p) :
    Set.InjOn (fun n => p*n) (x.S : Set ℕ) :=
  fun _ _ _ _ he => Nat.eq_of_mul_eq_mul_left hp he

theorem high_equal (hp : 0 < p) (A : ℕ) (T : Table) :
    (x.hi p).eval A T = contract x.D x.S A x.v x.u
      (fun m n => T (p*x.W) m (p*n)) := by
  unfold eval contract hi
  apply sum_congr rfl
  intro d _
  rw [sum_image (x.inject hp)]
  simp only [Nat.mul_div_cancel_left _ hp]

theorem low_equal (hp : 0 < p) (ha : p.Coprime A) (T : Table) :
    (x.lo p).eval A T = contract x.D x.S A x.v x.u
      (fun m n => if p ∣ m then T x.W (m/p) n else 0) := by
  unfold eval contract lo
  rw [slice_sum _ hp]
  apply sum_congr rfl
  intro d _
  by_cases hd : p ∣ d
  · have hh := dvd_mul_of_dvd_right hd A
    simp only [if_pos hd,if_pos hh,pull,Nat.mul_div_cancel' hd,Nat.mul_div_assoc _ hd]
  · simp [hd,show ¬p ∣ A*d from fun h => hd (ha.dvd_of_dvd_mul_left h)]

theorem split (hp : 0 < p) (ha : p.Coprime A) (T : Table) :
    x.eval A (raiseAt p T) = (√p:ℂ)*((x.lo p).eval A T - (x.hi p).eval A T) := by
  rw [x.low_equal hp ha,x.high_equal hp]
  unfold eval contract raiseAt
  simp only [←sum_sub_distrib,mul_sum]
  apply sum_congr rfl
  intro d _
  apply sum_congr rfl
  intro l _
  ring

theorem cost_split (hp : 0 < p) (ha : p.Coprime A) (T : Table) :
    ‖x.eval A (raiseAt p T)‖ ≤ √p*(‖(x.lo p).eval A T‖ + ‖(x.hi p).eval A T‖) := by
  rw [x.split hp ha,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
  exact mul_le_mul_of_nonneg_left (norm_sub_le ..) (Real.sqrt_nonneg _)

theorem cost_two (hp : 0 < p) (hq : 0 < q) (ha : p.Coprime A)
    (hb : q.Coprime A) (T : Table) :
    ‖x.eval A (raiseAt p (raiseAt q T))‖ ≤ √(↑(p*q):ℝ)*
      (‖((x.lo p).lo q).eval A T‖ + ‖((x.lo p).hi q).eval A T‖ +
      (‖((x.hi p).lo q).eval A T‖ + ‖((x.hi p).hi q).eval A T‖)) := by
  apply (x.cost_split hp ha _).trans
  rw [Nat.cast_mul,Real.sqrt_mul (by positivity),mul_assoc,mul_add (√q)]
  exact mul_le_mul_of_nonneg_left
    (add_le_add ((x.lo p).cost_split hq hb T) ((x.hi p).cost_split hq hb T)) (by positivity)

theorem high_energy (hp : 0 < p) :
    MX58.energy (x.hi p).S (x.hi p).u = MX58.energy x.S x.u := by
  simp only [MX58.energy,hi,sum_image (x.inject hp),Nat.mul_div_cancel_left _ hp]

theorem fee_hi (hp : 0 < p) (P : ℕ) : (x.hi p).fee P = x.fee P := by
  unfold fee MX58.budget MX58.shape
  rw [high_energy x hp]
  simp only [hi,Nat.cast_mul,mul_div_mul_left _ _ (by positivity : (p:ℝ) ≠ 0)]

theorem fee_lo (hp : 0 < p) (P : ℕ) (hz : 0 < x.Z) (hf : 0 < x.F) :
    (x.lo p).fee P ≤ x.fee P := by
  unfold fee MX58.budget
  apply Real.sqrt_le_sqrt
  apply mul_le_mul_of_nonneg_right _ (MX58.shape_nn _ hf _ _)
  change (1+x.Z/p/P)*MX58.energy (slice x.D p) (pull x.v p) ≤ (1+x.Z/P)*MX58.energy x.D x.v
  exact mul_le_mul (add_le_add_right (div_le_div_of_nonneg_right
    (div_le_self hz.le (show 1 ≤ (p:ℝ) by exact_mod_cast hp)) (by positivity)) _)
    (pull_le ..) (MX58.energy_nn ..) (by positivity)

theorem high_band (hp : 0 < p) (h : Band x.S x.F) : Band (x.hi p).S (x.hi p).F := by
  refine ⟨mul_pos (by positivity : (0:ℝ) < p) h.1,?_⟩
  intro y hy
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
  obtain ⟨h₁,h₂⟩ := h.2 _ hz
  simp only [hi,Nat.cast_mul]
  rw [mul_left_comm (2:ℝ)]
  exact ⟨mul_lt_mul_of_pos_left h₁ (by positivity),mul_le_mul_of_nonneg_left h₂ (by positivity)⟩

end Cell
end MX67
