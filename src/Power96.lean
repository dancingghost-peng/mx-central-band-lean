import Decay96
open MeasureTheory Filter Set Real
open scoped Topology UpperHalfPlane ENNReal ContDiff MatrixGroups ComplexInnerProductSpace Classical
noncomputable section
namespace MX96
open ModularGroup
open scoped Modular Pointwise
open MX MX18 MX19 MX19.Estimate MX19.Estimate.Spec CongruenceSubgroup
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 44000
variable {n N i x y : ℕ} {sf : Squarefree n} {l : ℝ} {f : ℍ → ℂ} {s : Seeds32} {h : Bool} {sg : ℤ}
attribute [local irreducible] code32 origin32 key32
open MX90


def cost (R : ℝ) := ∑' n : ℕ, (2*R)^n/(n.factorial:ℝ)
theorem cost_pos {R : ℝ} (r : 0 ≤ R) : 0 ≤ cost R :=
  tsum_nonneg (fun n => by positivity)

theorem poly_bound {R : ℝ} {v z : ℂ} (h : -1/2 ≤ v.re) (e : ‖z‖ ≤ R) :
    ‖PS v z‖ ≤ ‖(Complex.Gamma (1+v))⁻¹‖ * cost R := by
  have s := (ps_sum h z).norm
  rw [cost,← tsum_mul_left]
  exact (norm_tsum_le_tsum_norm s).trans (s.tsum_le_tsum (jc_cost h le_rfl e)
    ((Real.summable_pow_div_factorial _).mul_left _))

def cylinder (v : ℂ) (r : ℝ) (z : ℂ) := (r:ℂ)^v * PS v z

theorem cylinder_j (v : ℂ) (x : ℝ) :
    besselJ v x = cylinder v (x/2) ((↑(x/2:ℝ):ℂ)^2) := by
  rw [besselJ,cylinder,PS,Complex.ofReal_div,Complex.ofReal_ofNat]
  congr 1
  apply tsum_congr
  intro n
  rw [jTerm,jConst,jOrder,neg_eq_neg_one_mul,mul_pow]
  ring

theorem circle {v : ℂ} {r R : ℝ} {z : ℂ} (h : v.re=0)
    (p : 0 < r) (a : ‖z‖ ≤ R) :
    ‖cylinder v r z‖ ≤ ‖(Complex.Gamma (1+v))⁻¹‖ * cost R := by
  rw [cylinder,norm_mul,norm_power p h,one_mul]
  exact poly_bound (by rw [h];norm_num) a

theorem disk (K : Set ℝ) (d : IsCompact K) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ x ∈ K, 4*π*Real.exp x/2 ≤ R := by
  obtain ⟨R,r⟩ := d.exists_bound_of_continuousOn
    (f:=fun x => 4*π*Real.exp x/2) (by fun_prop)
  exact ⟨|R|,abs_nonneg _,fun x hx => (le_abs_self _).trans ((r x hx).trans (le_abs_self _))⟩

theorem natural {n : ℕ} {r R : ℝ} (hr : 0 < r) (a : r ≤ R) :
    ‖cylinder n r ((r:ℂ)^2)‖ * Real.sqrt n ≤ cost R*cost (R^2) := by
  have rz : 0 ≤ R := hr.le.trans a
  have z : ‖(r:ℂ)^2‖ ≤ R^2 := by
    rw [norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr]
    exact pow_le_pow_left₀ hr.le a 2
  have e := poly_bound (v:=(n:ℂ)) (by simp;linarith [Nat.cast_nonneg (α:=ℝ) n]) z
  rw [add_comm,Complex.Gamma_nat_eq_factorial,norm_inv,Complex.norm_natCast] at e
  have j : Real.sqrt n ≤ (2:ℝ)^n := by
    have t : (n:ℝ) < (2:ℝ)^n := by exact_mod_cast Nat.lt_two_pow_self (n:=n)
    exact (Real.sqrt_le_iff.mpr ⟨by positivity,t.le.trans
      (le_self_pow₀ (one_le_pow₀ (by norm_num)) (by decide))⟩)
  have b := (Real.summable_pow_div_factorial (2*R)).sum_le_tsum {n} (by intro m _;positivity)
  rw [Finset.sum_singleton] at b
  rw [cylinder,Complex.cpow_natCast]
  rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr]
  refine (mul_le_mul (mul_le_mul (pow_le_pow_left₀ hr.le a n) e
    (norm_nonneg _) (by positivity)) j (by positivity)
    (mul_nonneg (by positivity) (mul_nonneg (by positivity) (cost_pos (sq_nonneg _))))).trans ?_
  apply le_trans _ (mul_le_mul_of_nonneg_right b (cost_pos (sq_nonneg _)))
  rw [mul_pow]
  exact le_of_eq (by ring)
end MX96
