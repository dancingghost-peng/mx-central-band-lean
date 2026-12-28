import Sturm90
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
open CongruenceSubgroup ModularForm UpperHalfPlane
open scoped ModularForm MatrixGroups
set_option maxRecDepth 28000

/-- The integer-weight signature of the public Gamma0 theorem, unfolded.
The external implementation is not imported by this project. -/
def DeligneStatement : Prop :=
  ∀ (N : ℕ) [NeZero N] (k : ℤ), 2 ≤ k →
    ∀ f : CuspForm (Gamma0 N) k, (qExpansion 1 f).coeff 1 = 1 →
    (∀ p : ℕ, p.Prime → ¬p ∣ N → ∃ c : ℂ, ∀ n : ℕ,
      (qExpansion 1 f).coeff (p*n) +
        (if p ∣ n then (p:ℂ)^(k-1)*(qExpansion 1 f).coeff (n/p) else 0) =
          c * (qExpansion 1 f).coeff n) →
    ∀ p : ℕ, p.Prime → ¬p ∣ N →
      ‖(qExpansion 1 f).coeff p‖ ≤ 2*(p:ℝ)^(((k:ℝ)-1)/2)

theorem rp (D : DeligneStatement) : RP := by
  intro N _ k hk g h e p v w
  simpa only [Int.cast_natCast, a, wt] using D N k (by exact_mod_cast hk) g h e p v w

structure Surfaces : Prop where
  level : ∀ n : ℕ, ∀ sf : Squarefree n, Nonempty (SurfaceData sf)
  kim : Kim43

theorem Surfaces.geometry (S : Surfaces) : GeometryData := ⟨S.level,S.kim,sturm⟩

theorem common (S : Surfaces) (D : DeligneStatement) (K : Satake) (R : Articles) :
    ∃ s : Seeds32, Ready42 s ∧ Literature32 s Ω33 U39 :=
  simultaneous S.geometry (rp D) K R

theorem audited (S : Surfaces) (D : DeligneStatement) (K : Satake) (R : Articles)
    (ls : Large) (w : Walfisz) (abl : MX83.Positive83) (bt : IntervalBT)
    (pv : PV) (hb : HB)
    {base b radius : ℝ} (hs : 0 < base) (hd : 0 < radius) (φ : ℝ → ℝ)
    (flat : ∀ y, |y - 1/2| ≤ radius → φ y = 1/2)
    (X : ℕ → ℕ) (shell : ∀ᶠ H in atTop, H ≤ X H ∧ X H < 2*H)
    (mask : ℕ → ℕ → ℝ) (bad : ℕ → ℕ → Prop) [∀ H, DecidablePred (bad H)]
    (bounded : ∀ H q, |mask H q| ≤ 1) :
    Tendsto (fun H => original H (X H) (moduli H (X H) b)
      (MX.coeff (mask H) (bad H)) (singular base (X H)) φ) atTop (𝓝 0) := by
  exact from_sources (b:=b) S.geometry (rp D) K R ls w abl bt pv hb hs hd φ flat X shell mask bad bounded
end MX90
