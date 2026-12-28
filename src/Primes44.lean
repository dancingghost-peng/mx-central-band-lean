import Units44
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

open Module Module.End
def aux44 (Q : ℕ) := (Finset.Ico Q (2*Q)).filter fun q => q.Prime ∧ q%4 = 3
def small44 (Q : ℕ) := (Finset.range Q).filter fun q => q.Prime ∧ q%4 = 3
def total44 (Q : ℕ) := ∑ q ∈ small44 Q, Real.log q
def PNT44 := Tendsto (fun Q : ℕ => total44 Q / Q) atTop (𝓝 (1/2 : ℝ))

theorem split44 (Q : ℕ) : total44 (2*Q) = total44 Q + ∑ q ∈ aux44 Q, Real.log q := by
  have e : small44 (2*Q) = small44 Q ∪ aux44 Q := by
    ext q
    simp only [small44,aux44,Finset.mem_union,mem_filter,Finset.mem_range,Finset.mem_Ico]
    grind
  have h : Disjoint (small44 Q) (aux44 Q) := by
    simp only [Finset.disjoint_left,small44,aux44,mem_filter,Finset.mem_range,Finset.mem_Ico]
    grind
  rw [total44,e,sum_union h,total44]

theorem many44 (P : PNT44) :
    ∀ᶠ Q : ℕ in atTop, (1/10 : ℝ)*Q ≤ (aux44 Q).card * Real.log Q := by
  have big : Tendsto (fun Q : ℕ => 2*Q) atTop atTop :=
    tendsto_atTop_mono (f:=fun Q : ℕ => Q) (by intro Q; omega) tendsto_id
  filter_upwards [P.eventually (gt_mem_nhds (by norm_num : (1/2:ℝ) < 3/5)),
    (P.comp big).eventually (lt_mem_nhds (by norm_num : (2/5:ℝ) < 1/2)),
    eventually_ge_atTop 2] with Q h l u
  have pos : 0 < (Q:ℝ) := by exact_mod_cast (by omega : 0 < Q)
  have a := (div_lt_iff₀ pos).mp (show total44 Q / Q < 3/5 from h)
  have b := (lt_div_iff₀ (by positivity : (0:ℝ)<↑(2*Q:ℕ))).mp
    (show (2/5:ℝ) < total44 (2*Q) / ↑(2*Q:ℕ) from l)
  rw [split44] at b
  push_cast at b
  have y : ∑ q ∈ aux44 Q, Real.log q ≤ ∑ _q ∈ aux44 Q, 2 * Real.log Q := by
    apply sum_le_sum
    intro q hq
    have e := Finset.mem_Ico.mp (mem_filter.mp hq).1
    have r : q ≤ Q^2 := by nlinarith
    simpa [Real.log_pow] using Real.log_le_log (by exact_mod_cast (by omega : 0 < q))
      (show (q:ℝ) ≤ (Q:ℝ)^2 by exact_mod_cast r)
  rw [sum_const,nsmul_eq_mul] at y
  linarith

theorem supply44 (P : PNT44) (hp : p.Prime) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ d : ℕ in atTop,
      c*(p:ℝ)^d ≤ (aux44 (p^d)).card * Real.log ((p:ℝ)^d) := by
  refine ⟨1/10,by norm_num,?_⟩
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt hp.one_lt).eventually (many44 P)]
    with d e using by simpa using e

end Spec
end Estimate
end MX19
