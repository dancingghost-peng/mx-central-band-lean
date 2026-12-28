import LinkGreen91
import Cells91
import Boxes91
import Final90
open MeasureTheory Filter Set Real
open scoped Topology UpperHalfPlane ENNReal ContDiff MatrixGroups ComplexInnerProductSpace Classical
noncomputable section
namespace MX91
open MX MX18 MX19 MX19.Estimate MX19.Estimate.Spec CongruenceSubgroup
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
variable {n : ℕ} {sf : Squarefree n}

open MX48 MX53 MX89
set_option maxRecDepth 28000
structure Charts {n : ℕ} (sf : Squarefree n) where
  height : ℍ → ℝ
  measurable : Measurable height
  cells : Atlas n measurable
  C : ℝ
  cusp : CuspFlow sf height C

def surface (sf : Squarefree n) (p : Point) (d : Local n) (c : Charts sf) (e : Decay43 n) :
    MX90.SurfaceData sf where
  domain := ambient sf d
  green := green sf p d
  ends := ends sf d c.cells c.cusp
  boxes := boxes sf
  rapid := e

theorem cusp_compact (sf : Squarefree n) (d : Local n) (c : Charts sf) :
    IsCompactOperator (ambient sf d).j := (ends sf d c.cells c.cusp).compact

theorem cusp_resolvent (sf : Squarefree n) (d : Local n) (c : Charts sf) :
    IsCompactOperator (resolvent43 (ambient sf d).j) := compactResolvent43 (cusp_compact sf d c)

structure Data : Prop where
  point : Point
  localData : ∀ n, Squarefree n → Local n
  charts : ∀ n, ∀ sf : Squarefree n, Nonempty (Charts sf)
  decay : ∀ n, Squarefree n → Decay43 n
  gap : Kim43

theorem surfaces (d : Data) : MX90.Surfaces where
  level n sf := by
    obtain ⟨c⟩ := d.charts n sf
    exact ⟨surface sf d.point (d.localData n sf) c (d.decay n sf)⟩
  kim := d.gap

theorem foundations (d : Data) : Foundations43 := MX90.foundations (surfaces d).geometry

open MX90
theorem audited (d : Data) (D : DeligneStatement) (K : Satake) (R : Articles)
    (ls : Large) (w : Walfisz) (abl : MX83.Positive83) (bt : IntervalBT)
    (pv : PV) (hb : HB)
    {base b radius : ℝ} (hs : 0 < base) (hd : 0 < radius) (φ : ℝ → ℝ)
    (flat : ∀ y, |y - 1/2| ≤ radius → φ y = 1/2)
    (X : ℕ → ℕ) (shell : ∀ᶠ H in atTop, H ≤ X H ∧ X H < 2*H)
    (mask : ℕ → ℕ → ℝ) (bad : ℕ → ℕ → Prop) [∀ H, DecidablePred (bad H)]
    (bounded : ∀ H q, |mask H q| ≤ 1) :
    Tendsto (fun H => original H (X H) (moduli H (X H) b)
      (MX.coeff (mask H) (bad H)) (singular base (X H)) φ) atTop (𝓝 0) := by
  exact MX90.audited (b:=b) (surfaces d) D K R ls w abl bt pv hb hs hd φ flat X shell mask bad bounded
end MX91
