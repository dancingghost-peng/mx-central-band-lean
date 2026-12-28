import Transform25
import Test25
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

variable {q X H P s M r : ℕ} {D S : Finset ℕ} {G W Y Z U T V : ℝ} {p : Test}
variable {f : NewLevel q} {B : MX18.Box q P r Y Z D S p}
structure KernelData (H X : ℕ) (U T : ℝ) (f : NewLevel q)
    (B : MX18.Box q P r Y Z D S p) where
  G : ℝ
  W : ℝ
  L : ℕ
  prim : Primary f G W
  bits : X^2 < 2^L
  bw : W ≤ U
  bg : G ≤ U*T^184
  bl : (L:ℝ) ≤ U
  bn : B.N ≤ H^4
  sz : (B.L:ℝ)+1 ≤ U
  ud : (B.U:ℝ) ≤ U
  wd : (B.W:ℝ) ≤ U
  cf : f.C ≤ U*T^184

def bandC (p : Test) := Classical.choose (shift_uniform p)
theorem bandC_ge (p : Test) : 1 ≤ bandC p := (Classical.choose_spec (shift_uniform p)).1

theorem KernelData.basic (a : KernelData H X U T f B) {g : Test} {v : ℝ}
    (eq : p = pshift g Y v) (h : 1+|v| ≤ V) (hc : bandC g ≤ U) :
    Nonempty (Basic H X U T V f B) := by
  refine ⟨⟨a.G,a.W,a.L,a.prim,a.bits,a.bw,a.bg,a.bl,a.bn,a.sz,a.ud,a.wd,a.cf,?_⟩⟩
  rw [eq]
  apply ((Classical.choose_spec (shift_uniform g)).2 Y v V h).trans
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact hc.trans (by simpa using pow_le_pow_right₀ ((bandC_ge g).trans hc) (by decide : 1 ≤ 3))

end Estimate
end MX19
