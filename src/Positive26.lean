import Residual26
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
def classic (q x y c : ℕ) :=
  ∑ u : Fib q c, (𝐞 (x*(u.val.z:ℝ)/c) : ℂ) * (𝐞 (y*(u.val.inv:ℝ)/c) : ℂ)

def entryTerm (q x y c : ℕ) (H : ℝ → ℂ) :=
  classic q x y c * H (Real.log x + Real.log y - 2*Real.log c) / c

theorem unfold_entry {H : ℝ → ℂ} {m : ℂ → ℂ} {C : ℝ} (h : MellinData H m C)
    (q x y : ℕ) : Summable (fun c => entryTerm q x y c H) ∧
    sumEntry q H x y = ∑' c, entryTerm q x y c H := by
  let e := Equiv.sigmaFiberEquiv (@UnitIndex.c q)
  let g := fun u => geometric H x y (e u)
  have hg : Summable g := e.summable_iff.mpr (entry_summable h q x y)
  have he : (fun c => entryTerm q x y c H) = fun c => ∑' u : Fib q c, g ⟨c,u⟩ := by
    funext c
    rw [tsum_fintype,entryTerm,classic,sum_mul,sum_div]
    apply sum_congr rfl
    intro u _
    change _ = geometric H x y u.val
    rw [geometric,u.property]
  rw [he,sumEntry,← e.tsum_eq (geometric H x y)]
  exact ⟨hg.sigma,hg.tsum_sigma⟩


variable {q : ℕ} {T : ℝ}
theorem arg_log (x y c : ℕ) (hx : 0 < x) (hy : 0 < y) (hc : 0 < c) :
    Real.exp ((Real.log x+Real.log y-2*Real.log c)/2) =
      Real.sqrt ((x:ℝ)*y)/c := by
  rw [show (Real.log x+Real.log y-2*Real.log c)/2 =
      (Real.log x+Real.log y)/2-Real.log c by ring, Real.exp_sub, Real.exp_log (by positivity),
      ← Real.log_mul (by positivity) (by positivity), ← Real.log_sqrt (by positivity),Real.exp_log (by positivity)]

theorem unfold_kernel {m : ℂ → ℂ} {C : ℝ} (g : MellinData (logKernel T) m C)
    (q x y : ℕ) (hx : 0 < x) (hy : 0 < y) :
    sumEntry q (logKernel T) x y =
    geometricSide q (classic q) (kernelT T) x y := by
  rw [(unfold_entry g q x y).2]
  apply tsum_congr
  intro c
  by_cases hc : 0 < c ∧ q ∣ c
  · rw [if_pos hc,entryTerm,logKernel,arg_log x y c hx hy hc.1]
    ring
  have hh : classic q x y c = 0 := by
    apply sum_eq_zero
    intro u _
    exact (hc (u.property ▸ And.intro u.val.hc u.val.level_dvd)).elim
  simp [hc,entryTerm,hh]

end Spec

end Estimate
end MX19
