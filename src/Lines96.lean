import Scalar96
import Pole96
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


theorem calibration {a : Family N} (p : a.Valid) (t : a.live h i) (q : 0<n) :
    a.bk h i n * normBK42 h (a.k h i) (a.ν h i) = a.dr h i n * normDr42 h n := by
  obtain ⟨u,hu,z⟩ := shape31_some (hol:=h) (k:=a.k h i) (ν:=a.ν h i) (p.range_ok h i t)
  obtain ⟨l,r⟩ := p.common h i t n q u hu
  exact mul_right_cancel₀ z (l.symm.trans r)

def density (g : ℂ → ℂ) (x y : ℕ) (m : DivAt N) (u : ℝ) :=
  g u * principal42 m u x * star (principal42 m u y) / (2*π)

theorem rewrite_line (sf : Squarefree N) (g : ℂ → ℂ) (x y : ℕ) (m : DivAt N) :
    density g x y m = fun u : ℝ => g u * unitLine N m u x * star (unitLine N m u y) := by
  funext u
  have d := line_eq42 sf (fixedLine42 N) g x y m u
  rw [lineSum42,channels_one sf m,Finset.sum_singleton,if_pos rfl] at d
  simpa only [fixedLine42,one_mul,density] using d

theorem forward_integral (z : Tail) (sf : Squarefree N) {g : ℂ → ℂ} (p : Adm31 g)
    (hx : 0<x) (hy : 0<y) (m : DivAt N) : Integrable (density g x y m) := by
  obtain ⟨_,hz⟩ := zeta_transfer42 (pole z)
  rw [rewrite_line sf]
  exact pos_line32 hz p hx hy m

theorem reverse_integral (z : Tail) (sf : Squarefree N) (e : sg=1 ∨ sg= -1)
    {H : ℝ → ℂ} (p : Test) (v : ∀ u, H (Real.exp u) = p.f u)
    (hx : 0<x) (hy : 0<y) (m : DivAt N) :
    Integrable (density (fun t => mell42 H (waveKernel sg t)) x y m) := by
  obtain ⟨_,hz⟩ := zeta_transfer42 (pole z)
  rw [rewrite_line sf]
  simp_rw [mell_exp42]
  exact inv_line32 hz e p v hx hy 0 m

theorem mixed {ι : Type} [Fintype ι] (a b : ι → ℂ) (w : ι → ℂ) (u : ∀ i, ‖w i‖ = 1) :
    ∑ i, (w i * a i) * star (w i * b i) = ∑ i, a i * star (b i) := by
  refine Finset.sum_congr rfl fun i _ => ?_
  have e : w i * star (w i) = 1 := by
    change w i * (starRingEnd ℂ) (w i) = 1
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,u];norm_num
  rw [star_mul',mul_mul_mul_comm,e,one_mul]

theorem duplicated : (∑ i : Fin 2, (if i=0 then (2:ℝ) else 0)) =
    (∑ _ : Fin 2, (1:ℝ)) ∧
    (∑ i : Fin 2, (if i=0 then (2:ℝ) else 0)^2) =
      2*(∑ _ : Fin 2, (1:ℝ)^2) := by norm_num [Fin.sum_univ_two]
end MX96
