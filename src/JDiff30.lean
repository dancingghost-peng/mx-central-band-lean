import Hol30
import Reflect28
open Finset
open MeasureTheory Real FourierTransform
open scoped FourierTransform ContDiff
noncomputable section
namespace MX19
set_option autoImplicit false
set_option maxHeartbeats 2200000
open MX18
open Filter
open MX
open scoped Classical
namespace Estimate


namespace Spec
open Set

open scoped Topology

def jprod (s v : ℂ) :=
    powerPi s * Complex.Gamma ((s+v)/2) * Complex.Gamma ((s-v)/2) * Complex.cos (π*s/2)

theorem jm_diff {s v : ℂ} (hp : 0 < ((s+v)/2).re) (hm : 0 < ((s-v)/2).re) :
    jm v s - jm (-v) s = -jprod s v * Complex.sin (π*v/2) / π := by
  rw [jm,jm,sub_neg_eq_add,← sub_eq_add_neg,
    div_eq_mul_inv (powerPi s*_) (Complex.Gamma _),div_eq_mul_inv (powerPi s*_) (Complex.Gamma _),
    recip_reflection hm,recip_reflection hp,show (π:ℂ)*((s-v)/2) = π*s/2-π*v/2 by ring,
    show (π:ℂ)*((s+v)/2) = π*s/2+π*v/2 by ring,Complex.sin_sub,Complex.sin_add,jprod]
  ring

theorem jprod_sym (s v : ℂ) : jprod s (2*Complex.I*v) = maassSymbol 1 v s := by
  rw [jprod,maassSymbol,scalar,if_pos rfl,show (s+2*Complex.I*v)/2 = s/2+Complex.I*v by ring,
    show (s-2*Complex.I*v)/2 = s/2-Complex.I*v by ring]

theorem nsinh30 {v : ℂ} (hv : |v.im| ≤ 7/64) (h : v ≠ 0) :
    Complex.sinh (π*v) ≠ 0 := by
  intro he
  have hh : Complex.sin (π*v*Complex.I) = 0 := by rw [Complex.sin_mul_I,he];simp
  obtain ⟨n,en⟩ := Complex.sin_eq_zero_iff.mp hh
  have heq : v*Complex.I = (n:ℂ) := by
    apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')
    rw [← mul_assoc,en,mul_comm]
  have hn := congrArg Complex.re heq
  simp at hn
  rw [abs_le] at hv
  have hl : (-1:ℝ) < n ∧ (n:ℝ) < 1 := by constructor <;> linarith [hv.1,hv.2]
  have hh : (-1:ℤ) < n ∧ n < 1 := by exact_mod_cast hl
  rw [show n = 0 by omega,Int.cast_zero] at heq
  exact (mul_ne_zero h Complex.I_ne_zero) heq

end Spec

end Estimate
end MX19
