import Ode40
open MeasureTheory Filter Set Real
open scoped Topology UpperHalfPlane ENNReal ContDiff
noncomputable section
namespace MX19
namespace Estimate
namespace Spec
set_option autoImplicit false
set_option maxHeartbeats 900000

open scoped MatrixGroups Modular Pointwise ComplexInnerProductSpace
open CongruenceSubgroup ModularGroup Finset
open scoped Classical
variable {n m i j p q k : ℕ} {h : Bool} {F G H : Field31} {f g : ℍ → ℂ}
open scoped NNReal
variable {l t a b x y : ℝ} {u v w : ℝ → ℂ}

def k40 (ν : ℝ) (t : ℝ) := KK (Complex.I * order ν) (t/2)
def delta40 (ν : ℝ) (t : ℝ) := (k_radial (Complex.I * order ν)).δ (t/2)

theorem dk40 (ν : ℝ) (ht : 0 < t) :
    HasDerivAt (k40 ν) (delta40 ν t / t) t := by
  let v := Complex.I * order ν
  have e := ((k_radial v).first _ (half_pos ht)).scomp t ((hasDerivAt_id' t).div_const 2)
  convert! e using 1
  simp only [delta40,Complex.real_smul,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat,v]
  ring

theorem ddelta40 (ν : ℝ) (ht : 0 < t) :
    HasDerivAt (delta40 ν) ((((2*π*t:ℝ):ℂ)^2-ν)*k40 ν t / t) t := by
  let v := Complex.I * order ν
  have e := ((k_radial v).second _ (half_pos ht)).scomp t ((hasDerivAt_id' t).div_const 2)
  convert! e using 1
  simp only [k40,Complex.real_smul,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat,v,
    Complex.ofReal_mul,mul_pow,Complex.I_sq,order_sq31]
  ring

theorem kEquation40 (ν : ℝ) (k : ℕ) :
    Eq40 (1/4+ν) (shape31 false k ν) := by
  let d := fun t => (delta40 ν t + k40 ν t/2) / (Real.sqrt t : ℂ)
  have h (s : ℝ) (hs : 0 < s) : (Real.sqrt s:ℂ)^2 = (s:ℂ) := by
    rw [← Complex.ofReal_pow,Real.sq_sqrt hs.le]
  change Eq40 _ (fun t => (Real.sqrt t:ℂ)*k40 ν t)
  apply Eq40.mk' (v:=d)
  · intro t ht
    have nz := Complex.ofReal_ne_zero.mpr ht.ne'
    have sy := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 ht).ne'
    convert! ((Real.hasDerivAt_sqrt ht.ne').ofReal_comp.mul (dk40 ν ht)) using 1
    unfold d
    push_cast
    field_simp
    linear_combination (-2*delta40 ν t) * (h t ht)
  intro t ht
  have nz := Complex.ofReal_ne_zero.mpr ht.ne'
  have sy := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 ht).ne'
  convert! ((ddelta40 ν ht).add ((dk40 ν ht).div_const 2)).div
    ((Real.hasDerivAt_sqrt ht.ne').ofReal_comp) sy using 1
  rw [Complex.real_smul,potential40]
  push_cast
  field_simp
  simp only [Pi.add_apply]
  generalize hs : (Real.sqrt t : ℂ) = r
  have e := h t ht
  rw [hs] at e
  rw [← e]
  ring

end Spec
end Estimate
end MX19
