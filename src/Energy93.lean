import Jet93
open MeasureTheory Filter Set Real
open scoped Topology UpperHalfPlane ENNReal ContDiff MatrixGroups ComplexInnerProductSpace Classical
noncomputable section
namespace MX93
open MX91 ModularGroup
open scoped Modular Pointwise
open MX MX18 MX19 MX19.Estimate MX19.Estimate.Spec CongruenceSubgroup
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
variable {n : ℕ} {sf : Squarefree n}

open MX92
variable {f : ℍ → ℂ}
def E (f : ℍ → ℂ) (z : ℍ) := ‖grad 1 f z‖^2 + ‖grad Complex.I f z‖^2
theorem Epos (f : ℍ → ℂ) (z : ℍ) : 0≤E f z := add_nonneg (sq_nonneg _) (sq_nonneg _)
theorem Jet.ec (j : Jet f) : Continuous (E f) := ((j.gc 1).norm.pow 2).add ((j.gc _).norm.pow 2)
theorem energy_pair (f : ℍ → ℂ) (z : ℍ) : E f z =
    pair (coord37 f Complex.re) (coord37 f Complex.re) z +
    pair (coord37 f Complex.im) (coord37 f Complex.im) z := by
  simp only [E,grad,norm_mul,Complex.norm_real,mul_pow,Real.norm_of_nonneg z.im_pos.le,
    Complex.sq_norm,Complex.normSq_apply,MX92.pair]
  ring

def shift (a : G33) (f : ℍ → ℂ) (z : ℍ) := f (a • z)
def act1 (a : G33) : eff33 1 :=
  ⟨_,Subgroup.mem_map.mpr ⟨a,gamma33.mpr (by simp),rfl⟩⟩
theorem moved_sm {P : ℂ → ℝ} (h : Sm (coord37 f P)) (g : G33) :
    Sm (coord37 (shift g f) P) := by
  have t := sm_move h (act1 g)
  have b : wrap (fun z : ℍ => coord37 f P (act1 g • z : ℍ)) = coord37 (shift g f) P := by
    funext z
    by_cases e : 0 < z.im
    · rw [wrap,dif_pos e]
      exact coord37val f P (act1 g • (⟨z,e⟩ : ℍ)) |>.trans (by rw [coord37,dif_pos e];rfl)
    simp [wrap,coord37,e]
  rwa [←b]
theorem Jet.shifted (j : Jet f) (g : G33) : Jet (shift g f) :=
  jet_mk (moved_sm j.rr _) (moved_sm j.ii _)

theorem move_pair {P : ℂ → ℝ} (h : Sm (coord37 f P)) (g : G33) (z : ℍ) :
    pair (coord37 (shift g f) P) (coord37 (shift g f) P) z =
      pair (coord37 f P) (coord37 f P) (g • z) := by
  let q := moved_sm h g
  have a (w : ℍ) : coord37 (shift g f) P w = coord37 f P (act1 g • w : ℍ) :=
    (coord37val _ _ w).trans (coord37val f P (act1 g • w)).symm
  have t := natural h q (act1 g) a z
  have b := natural (h.mul h) (q.mul q) (act1 g) (fun w => congrArg (fun r => r*r) (a w)) z
  rw [product q q,product h h,a z,t] at b
  change _ = pair _ _ (act1 g • z)
  linarith

theorem Jet.trans (j : Jet f) (a : G33) (z : ℍ) : E (shift a f) z = E f (a • z) := by
  rw [energy_pair,energy_pair,move_pair j.rr,move_pair j.ii]
theorem Jet.invariant (j : Jet f) (h : Autom33 n false 0 f) : Orb n (E f) := by
  intro g z
  obtain ⟨a,b,e⟩ := repr33 g
  have t : shift a f = f := funext (stable36 h a b)
  rw [e,←j.trans,t]
end MX93
