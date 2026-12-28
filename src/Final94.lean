import Series94
import Start94
open MeasureTheory Filter Set Real
open scoped Topology UpperHalfPlane ENNReal ContDiff MatrixGroups ComplexInnerProductSpace Classical
noncomputable section
namespace MX94
open MX91 ModularGroup
open scoped Modular Pointwise
open MX MX18 MX19 MX19.Estimate MX19.Estimate.Spec CongruenceSubgroup
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
variable {n : ℕ} {sf : Squarefree n} {l y : ℝ} {f : ℍ → ℂ}

open MX48 MX53 MX89
set_option maxRecDepth 28000

theorem at_chart (sf : Squarefree n) (b : Autom33 n false 0 f)
    (m : MemLp f 2 (area43 n)) (c : Continuous f) (e : Eigen37 l f)
    (v : ∀ a : G33, ∀ {y : ℝ} (hy : 0 < y),
      (∫ x in (0:ℝ)..n, line38 (Slash33 false 0 a f) hy x) = 0) (a : G33) :
    let g := Slash33 false 0 a f
    TendstoUniformlyOn (fun I : Finset ℤ => fun z => ∑ k ∈ I, scaled n g k z)
      (fun z : ℍ => z.im^2 • g z) atTop {z : ℍ | start n l ≤ z.im} ∧
    ∀ z : ℍ, start n l ≤ z.im → ‖g z‖ ≤ (∑' k, major n l g k) / z.im^2 := by
  let g := Slash33 false 0 a f
  have p : 1 ≤ (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero sf.ne_zero
  have q := pull_eigen a e
  have i := mass_int (strip sf a b c m)
  have r (y : ℝ) (h : 0 < y) : row g y = line38 g h := funext fun x => plane_pt g x h
  have u (y : ℝ) (h : 0 < y) : Function.Periodic (row g y) n := by
    rw [r y h]
    exact atCusp38 b a h
  have w (y : ℝ) (h : 0 < y) : (∫ x in (0:ℝ)..n, row g y x) = 0 := by
    rw [r y h]
    exact v a h
  exact ⟨uniform_series p q i u w,pointwise p q i u w⟩

theorem decay (sf : Squarefree n) : Decay43 n := by
  intro f l b m c e v a
  exact ⟨_,start n l,(at_chart sf b m c e v a).2⟩

def make (sf : Squarefree n) : MX90.SurfaceData sf :=
  MX93.make sf (decay sf)

theorem data (k : Kim43) : MX93.Remaining := ⟨fun _ sf => decay sf,k⟩
theorem foundations_of (k : Kim43) : Foundations43 := MX93.foundations_of (data k)

open MX90
theorem mx_zero (d : Kim43) (D : DeligneStatement) (K : Satake) (R : Articles)
    (ls : Large) (w : Walfisz) (abl : MX83.Positive83) (bt : IntervalBT)
    (pv : PV) (hb : HB)
    {base b radius : ℝ} (hs : 0 < base) (hd : 0 < radius) (φ : ℝ → ℝ)
    (flat : ∀ y, |y - 1/2| ≤ radius → φ y = 1/2)
    (X : ℕ → ℕ) (shell : ∀ᶠ H in atTop, H ≤ X H ∧ X H < 2*H)
    (mask : ℕ → ℕ → ℝ) (bad : ℕ → ℕ → Prop) [∀ H, DecidablePred (bad H)]
    (bounded : ∀ H q, |mask H q| ≤ 1) :
    Tendsto (fun H => original H (X H) (moduli H (X H) b)
      (MX.coeff (mask H) (bad H)) (singular base (X H)) φ) atTop (𝓝 0) := by
  exact MX93.mx_zero (b:=b) (data d) D K R ls w abl bt pv hb hs hd φ flat X shell mask bad bounded
end MX94
