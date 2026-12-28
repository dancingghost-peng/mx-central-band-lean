import Imag96
import Power96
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

open scoped ComplexConjugate

theorem holo : Local hols := by
  intro K d
  obtain ⟨R,a,p⟩ := disk K d
  have b := cost_pos a
  have c := cost_pos (sq_nonneg R)
  refine ⟨2*π*(cost R*cost (R^2)),by positivity,?_⟩
  rintro _ _ ⟨k,hk,_,rfl,rfl⟩ _ x hx
  let n := k-1
  have e : (k:ℂ)-1 = (n:ℂ) := by unfold n;rw [Nat.cast_sub (by omega),Nat.cast_one]
  rw [phys,holKernel,e,cylinder_j,norm_mul,norm_mul,norm_mul,norm_pow,Complex.norm_I,
      one_pow,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos,
      norm_pow,Complex.norm_natCast,Real.sqrt_sq (by positivity),mul_assoc]
  norm_num only [Complex.norm_ofNat]
  exact mul_le_mul_of_nonneg_left (natural (by positivity) (p x hx)) (by positivity)

theorem high_order {v : ℝ} (hv : -(7/64)^2 ≤ v) (a : 1 ≤ ‖mult (order v)‖) :
    ∃ t : ℝ, 1 ≤ 2*t ∧ order v = (t:ℂ) ∧ Real.sqrt ‖mult (order v)‖ = 2*t := by
  rw [Spec.mult,norm_mul,norm_neg,norm_pow,show ‖(4:ℂ)‖=4 by norm_num] at a ⊢
  by_cases h : v < 0
  · rw [order,if_pos h,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,
        sq_abs,Real.sq_sqrt (by linarith)] at a
    linarith
  rw [order,if_neg h,Complex.norm_real,Real.norm_eq_abs,sq_abs] at a ⊢
  refine ⟨Real.sqrt v,?_,rfl,?_⟩
  · nlinarith [Real.sqrt_nonneg v]
  · rw [show 4*(Real.sqrt v)^2 = (2*Real.sqrt v)^2 by ring,Real.sqrt_sq (by positivity)]

def comb (t r : ℝ) (z : ℂ) :=
  (π:ℂ)*Complex.I / Complex.sinh (π*t) *
    (cylinder (orderP t) r z - cylinder (-orderP t) r z)

theorem comb_bound {t r R : ℝ} {z : ℂ} (a : 1 ≤ 2*t) (b : 0<r) (h : ‖z‖ ≤ R) :
    ‖comb t r z‖ * Real.sqrt (2*t) ≤ 4*π*cost R := by
  have p : 0 < t := by linarith
  have u : 0 < Real.sinh (π*t) := Real.sinh_pos_iff.mpr (by positivity)
  let V := ‖(Complex.Gamma (1+orderP t))⁻¹‖
  have l := circle (v:=orderP t) (by simp [orderP]) b h
  have m := circle (v:=-orderP t) (by simp [orderP]) b h
  have eq : 1 + -orderP t = conj (1+orderP t) := by
    have e : conj (2:ℂ) = 2 := by rw [show (2:ℂ)=1+1 by norm_num,map_add,map_one]
    simp [orderP,e]
  rw [eq,Complex.Gamma_conj,← map_inv₀,Complex.norm_conj] at m
  rw [comb,norm_mul,norm_div,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos Real.pi_pos,← Complex.ofReal_mul,← Complex.ofReal_sinh,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos u]
  have c := cost_pos ((norm_nonneg z).trans h)
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    ((norm_sub_le _ _).trans (add_le_add l m)) (by positivity)) (by positivity)).trans ?_
  calc
    _ = (V*Real.sqrt (2*t)) * (2*π*cost R/Real.sinh (π*t)) := by unfold V;ring
    _ ≤ 2*Real.sinh (π*t) * (2*π*cost R/Real.sinh (π*t)) :=
      mul_le_mul_of_nonneg_right (gamma_it a) (by positivity)
    _ = _ := by field_simp;ring
/-- DLMF 10.27.4 for order 2it, after substituting 10.25.2. -/
def KI := ∀ t x : ℝ, 1 ≤ 2*t → 0 < x →
  let z := -((↑(x/2:ℝ):ℂ)^2)
  besselK (orderP t) x = (π:ℂ)/2 *
    ((cylinder (-orderP t) (x/2) z - cylinder (orderP t) (x/2) z) /
      Complex.sin (π*orderP t))

theorem kernel_as_series (k : KI) (sg : ℤ) {t y : ℝ} (a : 1 ≤ 2*t) (b : 0 < y) :
    let r := 4*π*y/2
    waveKernel sg t y = comb t r (if sg=1 then (r:ℂ)^2 else -((r:ℂ)^2)) := by
  have p : 0 < t := by linarith
  by_cases e : sg=1
  · simp only [waveKernel,e,if_true,evenJ,if_neg (Complex.ofReal_ne_zero.mpr p.ne'),
      cylinder_j,comb,orderP,neg_mul]
  simp only [waveKernel,e,if_false,comb]
  change 4 * _ * besselK (orderP t) _ = _
  have w := k t (4*π*y) a (by positivity)
  have c : Complex.sin (π*orderP t) =
      2*Complex.sinh (π*t)*Complex.cosh (π*t)*Complex.I := by
    rw [show (π:ℂ)*orderP t = 2*(π*t)*Complex.I by unfold orderP;ring,
        Complex.sin_mul_I,Complex.sinh_two_mul]
  have m : Complex.sinh (π*t) ≠ 0 := by
    rw [← Complex.ofReal_mul,← Complex.ofReal_sinh]
    exact Complex.ofReal_ne_zero.mpr (Real.sinh_pos_iff.mpr (by positivity)).ne'
  have n : Complex.cosh (π*t) ≠ 0 := by
    rw [← Complex.ofReal_mul,← Complex.ofReal_cosh]
    exact Complex.ofReal_ne_zero.mpr (Real.cosh_pos _).ne'
  dsimp only at w
  rw [w,c]
  field_simp
  ring_nf
  simp only [Complex.I_sq]
  ring

theorem fromKI (u : KI) : CompactBessel where
  weight := holo
  realAxis sg _ := by
    intro K d
    obtain ⟨R,a,p⟩ := disk K d
    have cc := cost_pos (sq_nonneg R)
    refine ⟨4*π*cost (R^2),by positivity,?_⟩
    rintro _ _ ⟨v,hv,rfl,rfl⟩ b x hx
    obtain ⟨t,h,r,z⟩ := high_order hv b
    rw [phys,z,r,kernel_as_series u sg h (Real.exp_pos x)]
    apply comb_bound h (by positivity)
    split <;> simp only [norm_neg,norm_pow,Complex.norm_real,Real.norm_eq_abs,
        abs_of_pos (show 0 < 4*π*Real.exp x/2 by positivity)] <;>
      exact pow_le_pow_left₀ (by positivity) (p x hx) 2
end MX96
