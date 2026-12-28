import Raw90
import Green90
import Root90
import End89
open MeasureTheory Filter Real
open scoped Topology UpperHalfPlane ENNReal ContDiff Classical
noncomputable section
namespace MX90
open Finset MX MX18 MX19 MX19.Estimate MX19.Estimate.Spec
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 10000
attribute [local irreducible] code32 origin32 key32
variable {N i j x y k : ℕ} {h : Bool} {s r : Seeds32} {U : ℝ} {sg : ℤ}

open MX48 MX53 MX89
set_option maxRecDepth 28000

structure SurfaceData {N : ℕ} (sf : Squarefree N) where
  domain : Ambient43 sf
  green : Green domain
  ends : Truncate43 domain.j
  boxes : Boxes43 N
  rapid : Decay43 N

def Sturm : Prop := ∀ N : ℕ, Squarefree N → ∀ k : ℕ, 2≤k → Even k → ∀ g : CF N k,
    (∀ n : ℕ, 0<n → n≤depth43 N k → a g n = 0) → g=0

def ZeroModes (N : ℕ) (f : ℍ → ℂ) : Prop :=
  ∀ b : G33, ∀ {y : ℝ} (hy : 0 < y),
    (∫ x in (0:ℝ)..N, line38 (Slash33 false 0 b f) hy x) = 0

def Exceptional (N : ℕ) (l : ℝ) (f : ℍ → ℂ) : Prop :=
  Autom33 N false 0 f ∧ MemLp f 2 (area43 N) ∧ Continuous f ∧ f ≠ 0 ∧
    Eigen37 l f ∧ 0 < l ∧ l < 1/4

structure GapData : Prop where
  residual : ∀ N, Squarefree N → ∀ l f, Exceptional N l f → ZeroModes N f
  cusp : ∀ N, Squarefree N → ∀ l f, Exceptional N l f → ZeroModes N f →
    ∃ t : ℝ, l = 1/4-t^2 ∧ |t| ≤ 7/64

theorem gap (d : GapData) : Kim43 := by
  intro n sf l f a b c h e v
  by_cases hl : l < 1/4
  · have z : Exceptional n l f := ⟨a,b,c,h,e,v,hl⟩
    obtain ⟨t,r,k⟩ := d.cusp n sf l f z (d.residual n sf l f z)
    obtain ⟨lo,hi⟩ := abs_le.mp k
    nlinarith
  linarith

structure GeometryData : Prop where
  level : ∀ n : ℕ, ∀ sf : Squarefree n, Nonempty (SurfaceData sf)
  kim : Kim43
  sturm : Sturm

theorem foundations (data : GeometryData) : Foundations43 where
  level n sf := by
    obtain ⟨u⟩ := data.level n sf
    exact ⟨⟨u.domain,stable u.green,u.ends,u.boxes,u.rapid⟩⟩
  kim := data.kim
  valence := v43 data.sturm

theorem simultaneous (L : GeometryData) (D : RP) (K : Satake) (R : Articles) :
    ∃ s : Seeds32, Ready42 s ∧ Literature32 s Ω33 U39 := by
  let A := (foundations L).spectral.decomp.blocks
  let T := (A.modes reg38).chain regular38 reg38 A.first40 (MX86.rootGood A (roots D K))
  exact ⟨T.build.seeds,A.ready42 T,A.literature42 T (reference R.read)⟩

theorem mx_zero (L : GeometryData) (D : RP) (K : Satake) (R : Articles)
    (ls : MX54.LS) (sw : MX79.SW) (abl : MX83.Positive83) (bt : MX87.Brun87)
    (pv : PV) (hb : HB)
    {base b η : ℝ} (hs : 0 < base) (hd : 0 < η) (φ : ℝ → ℝ)
    (flat : ∀ y, |y - 1/2| ≤ η → φ y = 1/2)
    (X : ℕ → ℕ) (shell : ∀ᶠ H in atTop, H ≤ X H ∧ X H < 2*H)
    (mask : ℕ → ℕ → ℝ) (bad : ℕ → ℕ → Prop) [∀ H, DecidablePred (bad H)]
    (bounded : ∀ H q, |mask H q| ≤ 1) :
    Tendsto (fun H => original H (X H) (moduli H (X H) b)
      (MX.coeff (mask H) (bad H)) (singular base (X H)) φ) atTop (𝓝 0) := by
  exact MX89.mx_zero (b:=b) (foundations L) (roots D K) (reference R.read)
    ls sw abl bt pv hb hs hd φ flat X shell mask bad bounded
end MX90
