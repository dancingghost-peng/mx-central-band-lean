import Scatter95
import Period95
open MeasureTheory Filter Set Real
open scoped Topology UpperHalfPlane ENNReal ContDiff MatrixGroups ComplexInnerProductSpace Classical
noncomputable section
namespace MX95
open MX91 ModularGroup
open scoped Modular Pointwise
open MX MX18 MX19 MX19.Estimate MX19.Estimate.Spec CongruenceSubgroup
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
variable {n : ℕ} {sf : Squarefree n} {l y : ℝ} {f : ℍ → ℂ}
open MX90

/-- A residue of a unit-width Eisenstein series, with its UNNORMALIZED
hyperbolic L² norm in the diagonal Maaß--Selberg relation. -/
structure Residue (n : ℕ) (y : ℝ) (F : ℂ → ℂ) (r : ℍ → ℂ) : Prop where
  invariant : Autom33 n false 0 r
  cont : Continuous r
  finite : MemLp r 2 (area43 n)
  pairing : Tendsto (fun z => (z-(y:ℂ))*F z) (𝓝[≠] (y:ℂ))
    (𝓝 (Complex.ofReal (∫ z, ‖r z‖^2 ∂area43 n)))

/-- The diagonal only, labelled by a representative of an open cusp.
No holomorphy in the exceptional interval or spectral gap is stipulated. -/
structure Scattering where
  entry : ℕ → G33 → ℂ → ℂ
  mero : ∀ {n}, Squarefree n → ∀ a, Meromorphic (entry n a)
  unfold_right : ∀ {n}, Squarefree n → ∀ a (z : ℂ), 1 < z.re → entry n a z = diag n z
  split : ∀ {n l f}, Squarefree n → Exceptional n l f → ∀ y : ℝ,
    1/2 < y → y < 1 → l = y*(1-y) →
    ∃ (u : ℍ → ℂ) (I : Finset G33) (c : G33 → ℂ) (r : G33 → ℍ → ℂ),
      CuspMean n u ∧ (∀ a ∈ I, Residue n y (entry n a) (r a)) ∧
      f = u + ∑ i ∈ I, c i • r i

theorem residue_zero (S : Scattering) (sf : Squarefree n)
    (p : 1/2 < y) (q : y < 1) (a : G33) (h : Residue n y (S.entry n a) f) : f = 0 := by
  have k := tendsto_nhds_unique h.pairing (no_pole (S.mero sf a) (S.unfold_right sf a) p q)
  exact null sf h.invariant h.cont h.finite (Complex.ofReal_eq_zero.mp k)

theorem parameter (p : 0 < l) (q : l < 1/4) :
    ∃ y : ℝ, 1/2 < y ∧ y < 1 ∧ l = y*(1-y) := by
  have a := Real.sqrt_pos.2 (sub_pos.mpr q)
  have b := Real.sq_sqrt (sub_nonneg.mpr q.le)
  exact ⟨1/2+Real.sqrt (1/4-l), by linarith, by nlinarith, by nlinarith⟩

theorem no_residual (S : Scattering) (sf : Squarefree n)
    (h : Exceptional n l f) : ZeroModes n f := by
  obtain ⟨y,p,q,v⟩ := parameter h.2.2.2.2.2.1 h.2.2.2.2.2.2
  obtain ⟨u,I,c,r,k,j,b⟩ := S.split sf h y p q v
  have z : (∑ i ∈ I, c i • r i) = 0 :=
    Finset.sum_eq_zero fun i hi => by rw [residue_zero S sf p q i (j i hi),smul_zero]
  rw [z,add_zero] at b
  exact recover h.1 h.2.2.1 (b.symm ▸ k : CuspMean n f)

theorem kim (S : Scattering) (R : Articles) : Kim43 := by
  intro n sf l f a m c d e p
  by_cases q : l < 1/4
  · have h : Exceptional n l f := ⟨a,m,c,d,e,p,q⟩
    obtain ⟨s,t⟩ := has_table R
    exact cusp t sf h (no_residual S sf h)
  linarith

open MX48 MX53 MX89
theorem via94 (S : Scattering) (D : DeligneStatement) (K : Satake) (R : Articles)
    (ls : Large) (w : Walfisz) (abl : MX83.Positive83) (bt : IntervalBT)
    (pv : PV) (hb : HB)
    {base b radius : ℝ} (hs : 0 < base) (hd : 0 < radius) (φ : ℝ → ℝ)
    (flat : ∀ y, |y - 1/2| ≤ radius → φ y = 1/2)
    (X : ℕ → ℕ) (shell : ∀ᶠ H in atTop, H ≤ X H ∧ X H < 2*H)
    (mask : ℕ → ℕ → ℝ) (bad : ℕ → ℕ → Prop) [∀ H, DecidablePred (bad H)]
    (bounded : ∀ H q, |mask H q| ≤ 1) :
    Tendsto (fun H => original H (X H) (moduli H (X H) b)
      (MX.coeff (mask H) (bad H)) (singular base (X H)) φ) atTop (𝓝 0) := by
  exact MX94.mx_zero (b:=b) (kim S R) D K R ls w abl bt pv hb hs hd φ flat X shell mask bad bounded
end MX95
