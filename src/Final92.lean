import Elliptic92
open MeasureTheory Filter Set Real
open scoped Topology UpperHalfPlane ENNReal ContDiff MatrixGroups ComplexInnerProductSpace Classical
noncomputable section
namespace MX92
open MX91
open MX MX18 MX19 MX19.Estimate MX19.Estimate.Spec CongruenceSubgroup
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
variable {n : ℕ} {sf : Squarefree n}

open MX48 MX53 MX89
set_option maxRecDepth 28000

theorem local_data (sf : Squarefree n) : MX91.Local n := MX91.tests sf (MX92.tests sf)

theorem real_green (sf : Squarefree n) :
    MX90.Green (ambient sf (local_data sf)) := MX91.real_green sf (MX92.tests sf)

theorem match_JJ (sf : Squarefree n)
    {f : ℍ → ℂ} {M : ℝ} (c : Continuous f) (b : ∀ z, ‖f z‖ ≤ M)
    (aut : Autom33 n false 0 f) (x : H n)
    (e : (x : ℍ → ℂ) =ᵐ[area43 n] f) :
    output sf plane c b full = resolvent43 (J n) x :=
  MX91.match_JJ sf (MX92.tests sf) c b aut x e

theorem compact_j (sf : Squarefree n) (c : MX91.Charts sf) :
    IsCompactOperator (ambient sf (local_data sf)).j := MX91.compact_j sf (MX92.tests sf) c

def make (sf : Squarefree n) (c : MX91.Charts sf) (e : Decay43 n) :
    MX90.SurfaceData sf := MX91.make sf (MX92.tests sf) c e

structure Remaining : Prop where
  charts : ∀ n, ∀ sf : Squarefree n, Nonempty (MX91.Charts sf)
  decay : ∀ n, Squarefree n → Decay43 n
  gap : Kim43

theorem data (d : Remaining) : MX91.Remaining :=
  ⟨fun _ sf => MX92.tests sf,d.charts,d.decay,d.gap⟩

theorem foundations_of (d : Remaining) : Foundations43 := MX91.foundations_of (data d)

open MX90
theorem mx_zero (d : Remaining) (D : DeligneStatement) (K : Satake) (R : Articles)
    (ls : Large) (w : Walfisz) (abl : MX83.Positive83) (bt : IntervalBT)
    (pv : PV) (hb : HB)
    {base b radius : ℝ} (hs : 0 < base) (hd : 0 < radius) (φ : ℝ → ℝ)
    (flat : ∀ y, |y - 1/2| ≤ radius → φ y = 1/2)
    (X : ℕ → ℕ) (shell : ∀ᶠ H in atTop, H ≤ X H ∧ X H < 2*H)
    (mask : ℕ → ℕ → ℝ) (bad : ℕ → ℕ → Prop) [∀ H, DecidablePred (bad H)]
    (bounded : ∀ H q, |mask H q| ≤ 1) :
    Tendsto (fun H => original H (X H) (moduli H (X H) b)
      (MX.coeff (mask H) (bad H)) (singular base (X H)) φ) atTop (𝓝 0) := by
  exact MX91.mx_zero (b:=b) (data d) D K R ls w abl bt pv hb hs hd φ flat X shell mask bad bounded
end MX92
