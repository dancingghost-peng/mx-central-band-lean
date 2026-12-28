import Pure82
open Finset Filter
noncomputable section
namespace MX82
open MX Real MX79
open MX80 MX81
open MeasureTheory
open scoped FourierTransform ComplexConjugate
open MX53 (tau tn)
open MX76 (Env slack76 environs)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
variable {H X M N m n p q r g t a b k s w v l u i j d : ℕ}
variable {P Q S : Finset ℕ} {G A B U : ℝ} {c f : ℕ → ℝ}

variable {W : Trip → ℂ}
theorem diagonal (w : Chart H X t M N b Q f) (hu : 0≤U)
    (hh : U < (N:ℝ)^2) (hw : Slim N U W) (q d : ℕ) (S : Finset ℕ) :
    |eqPart X N b q d S U W| ≤ 32*(N:ℝ)^2*U := by
  unfold eqPart
  apply (abs_sum_le_sum_abs ..).trans
  apply le_trans (b:=∑ _z ∈ zeros X N b q d S U, (1:ℝ))
  · apply sum_le_sum
    intro z hz
    apply (Complex.abs_re_le_norm _).trans
    rw [norm_mul,Complex.norm_conj,single,single,norm_mul,norm_mul,Circle.norm_coe,
      Circle.norm_coe,mul_one,mul_one]
    exact norm_pair hw (of_pair (mem_filter.mp hz).1)
  rw [sum_const,nsmul_eq_mul,mul_one]
  exact zero_count w hu hh q d S

theorem all_invoice (hn : 0<N) (hb : b≤2*N) (hu : 0≤U)
    (hw : Slim N U W) (X g : ℕ) (S : Finset ℕ) :
    Invoice X N b g S U (coeff82 W) := by
  intro K J hj
  apply summed hn hb hu (show commonD X N b g S U ⊆ other X N b g g S U
    from Finset.Subset.refl _) _ _ K J hj
  intro z hz
  rw [coeff82,norm_mul,Complex.norm_conj]
  exact norm_pair hw (of_pair (mem_filter.mp hz).1)

end MX82

