import Flow68
open Finset Filter MeasureTheory Real
noncomputable section
namespace MX68
open MX MX18 MX19 MX19.Estimate MX19.Estimate.Spec MX49 MX58 MX67
open scoped FourierTransform Classical
set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 16000
variable {N j x y : ℕ} {L η ξ Z : ℝ} {sg : ℤ} {s : Seeds32}

variable {χ : ℝ → ℂ}

theorem measurable_region (j : ℕ) : MeasurableSet (region j) := by
  have h : Measurable boxJ :=
    (measurable_of_countable (Nat.log 2)).comp
      (show Measurable (fun u : ℝ => ⌊|2*u|⌋₊) from
        (show Measurable (fun u : ℝ => |2*u|) by fun_prop).nat_floor)
  exact h (measurableSet_singleton j)

theorem shifted (χ : ℝ → ℂ) (sg : ℤ) (t u : ℝ) :
    transformE (shiftTest χ t) sg 0 u = transformE χ sg t u := by
  simp [transformE,transform,shiftTest]

theorem entry (hz : lower113 Z) (hn : 0 < N)
    (hl : 2*Z*(N.divisors.card:ℝ) ≤ L) (χ : ℝ → ℂ) (sg : ℤ)
    (t : ℝ) (x y j : ℕ) (u : ℝ) :
    (fibre hz hn hl j u).mat (weight χ sg j t u) x y =
      (region j).indicator
        (fun v => ∑ m : DivAt N, densityLine N (shiftTest χ t) sg 0 x y m v) u := by
  by_cases hu : boxJ u = j
  · rw [Set.indicator_of_mem (show u ∈ region j from hu)]
    unfold Flow.mat tensor
    rw [← Finset.sum_attach]
    apply sum_congr rfl
    intro m _
    have hm : m.val ∈ (fibre hz hn hl j u).I := m.property
    change weight χ sg j t u m.val * (_ * star (rotate _ diag _ m.val y)) = _
    rw [diag_rot hm]
    have hi : m.val ∈ N.divisors := m.property
    simp only [densityLine,shifted,fibre,weight,hu,if_true,atHeight,label,hi,unitLine,mul_assoc]
  · rw [Set.indicator_of_notMem (show u ∉ region j from hu)]
    simp [Flow.mat,tensor,weight,hu]

def cpart (N : ℕ) (χ : ℝ → ℂ) (sg : ℤ) (t : ℝ) (x y j : ℕ) :=
  ∑ m : DivAt N, ∫ u in region j, densityLine N (shiftTest χ t) sg 0 x y m u

theorem sum_int (hz : lower113 Z) (hs : sg=1 ∨ sg= -1)
    (ξ t : ℝ) (hx : 0 < x) (hy : 0 < y) (m : DivAt N) :
    Integrable (densityLine N (shiftTest (cutoff ξ) t) sg 0 x y m) := by
  exact inv_line32 hz hs (modulate (mask ξ) (-t))
    (by intro u;simp [modulate,osc23,shiftTest,cutoff]) hx hy 0 m

theorem loc (hz : lower113 Z) (hn : 0 < N) (hl : 2*Z*(N.divisors.card:ℝ) ≤ L)
    (hs : sg=1 ∨ sg= -1) (ξ t : ℝ) (hx : 0 < x) (hy : 0 < y) (j : ℕ) :
    IntegrableOn
    (fun u => (fibre hz hn hl j u).mat (weight (cutoff ξ) sg j t u) x y)
    (Set.Icc (-ht58 j) (ht58 j)) := by
  simp_rw [entry]
  exact ((integrable_finsetSum univ (fun m _ =>
    sum_int (N:=N) hz hs ξ t hx hy m)).indicator (measurable_region j)).integrableOn

theorem match_cont (hz : lower113 Z) (hn : 0 < N)
    (hl : 2*Z*(N.divisors.card:ℝ) ≤ L)
    (hs : sg=1 ∨ sg= -1) (ξ t : ℝ) (hx : 0 < x) (hy : 0 < y) (j : ℕ) :
    (∫ u in Set.Icc (-ht58 j) (ht58 j),
      (fibre hz hn hl j u).mat (weight (cutoff ξ) sg j t u) x y) =
      cpart N (cutoff ξ) sg t x y j := by
  simp_rw [entry]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun u hu => Set.indicator_of_notMem (fun he => hu (in_band he)) _),
    integral_indicator (measurable_region j),integral_finsetSum univ
      (fun m _ => (sum_int (N:=N) hz hs ξ t hx hy m).integrableOn)]
  rfl

theorem cont_sum (hz : lower113 Z) (sf : Squarefree N) (a : Lines42 N)
    (hs : sg=1 ∨ sg= -1) (ξ t : ℝ) (hx : 0 < x) (hy : 0 < y) :
    HasSum (cpart N (cutoff ξ) sg t x y)
      (cont42 a (fun z => mell42 (shiftTest (cutoff ξ) t) (waveKernel sg z)) x y) := by
  rw [reverse_line42 sf]
  exact hasSum_sum (s:=univ) (f:=fun m j =>
    ∫ u in region j, densityLine N (shiftTest (cutoff ξ) t) sg 0 x y m u)
    (fun m _ => line_split (sum_int hz hs ξ t hx hy m))

end MX68
