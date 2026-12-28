import Common96
import Uniform96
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


theorem classical (D : DeligneStatement) (K : Satake) (t : MX95.Fourth)
    (f : BK14) (g : BK19) (j : KI) (u : DrReal)
    (weil : Weil42) (zeta : Tail) : Articles :=
  articles t D K f g (fromKI j) u weil zeta

open MX48 MX53 MX89
/-- Explicitly conditional. No Articles, cusp tables, or bounds on central
boxes are required as input. The scalar identities are classical imports. -/
theorem mx_zero (D : DeligneStatement) (K : Satake) (t : MX95.Fourth)
    (f : BK14) (g : BK19) (j : KI) (u : DrReal)
    (weil : Weil42) (zeta : Tail)
    (ls : Large) (w : Walfisz) (abl : MX83.Positive83) (bt : IntervalBT)
    (pv : PV) (hb : HB)
    {base b radius : ℝ} (hs : 0 < base) (hd : 0 < radius) (φ : ℝ → ℝ)
    (flat : ∀ y, |y - 1/2| ≤ radius → φ y = 1/2)
    (X : ℕ → ℕ) (shell : ∀ᶠ H in atTop, H ≤ X H ∧ X H < 2*H)
    (mask : ℕ → ℕ → ℝ) (bad : ℕ → ℕ → Prop) [∀ H, DecidablePred (bad H)]
    (bounded : ∀ H q, |mask H q| ≤ 1) :
    Tendsto (fun H => original H (X H) (moduli H (X H) b)
      (MX.coeff (mask H) (bad H)) (singular base (X H)) φ) atTop (𝓝 0) := by
  exact MX95.mx_zero (b:=b) D K (classical D K t f g j u weil zeta)
    ls w abl bt pv hb hs hd φ flat X shell mask bad bounded
end MX96
