import Bank31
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
namespace Modes31
variable {q : ℕ} (a : Modes31 q false)
def rest31 (sg : ℤ) (j i : ℕ) (x : ℕ) :=
  if i ∈ a.shell sg j then 0 else a.rho i x

theorem left_over31 (sg : ℤ) (j : ℕ) {x y : ℕ} {T : ℝ}
    (hs : Summable (fun i => rankOne T (a.e i) (a.rho i) x y)) :
    Summable (fun i => ‖rankOne T (a.e i) (a.rest31 sg j i) x y‖) := by
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ hs.norm
  intro i
  by_cases h : i ∈ a.shell sg j
  · simp [rest31,h,rankOne];positivity
  · simp [rest31,h,rankOne]

theorem trace_split31 (b : a.NewData) (sg : ℤ) (j : ℕ) {x y : ℕ}
    (hx : 0 < x) (hy : 0 < y) {T : ℝ}
    (hs : Summable (fun i => rankOne T (a.e i) (a.rho i) x y)) :
    selected (b.forms sg j) a.ν T x y +
      (∑' i, rankOne T (a.e i) (a.rest31 sg j i) x y) =
    ∑' i, rankOne T (a.e i) (a.rho i) x y := by
  apply eq_sub_iff_add_eq.mp
  rw [← hs.tsum_sub (summable_norm_iff.mp (a.left_over31 sg j hs))]
  rw [tsum_eq_sum (s:=a.shell sg j) (by
    intro i hi;simp [rest31,hi,rankOne])]
  apply sum_congr rfl
  intro i hi
  change i ∈ a.shell sg j at hi
  obtain ⟨hl,hf,_⟩ := a.shell_mem.mp hi
  change (spectralTest T (a.ν i) : ℂ) *
     (a.rho i 1 * a.eig i x * star (a.rho i 1 * a.eig i y : ℂ)) = _
  rw [b.coeff hl hf hx,b.coeff hl hf hy]
  simp [rankOne,rest31,hi,e,hl]

def forward31 (b : a.NewData) (bk : a.BK314) (sg : ℤ) (j : ℕ)
    {K : ℝ} (hk : 0 ≤ K) (hz : ∀ u, ‖recip u‖ ≤ K/2*(1+|u|)) :
    Trace314 (b.forms sg j) a.ν (4*2^j) where
  param := a.e
  rho := a.rest31 sg j
  lb := a.lower_e
  atom x hx := a.left_over31 sg j (a.tested31 bk (shellT j) x x hx hx).summable
  line x hx m := line_int31 (shellT j) hk hz m hx
  meas x y _ _ m := entry31_meas _ m x y
  formula x y hx hy := by
    have h := a.tested31 bk (shellT j) x y hx hy
    rw [← add_assoc,a.trace_split31 b sg j hx hy h.summable,h.tsum_eq,sub_add_cancel]

end Modes31

end Spec

end Estimate
end MX19
