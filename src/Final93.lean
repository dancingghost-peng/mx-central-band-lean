import Flow93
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

open MX48 MX53 MX89
set_option maxRecDepth 28000

theorem uniform (sf : Squarefree n) : ∃ M : ℝ, 0<M ∧
    ∀ Y : ℝ, 1≤Y → ∀ r : ℝ, 0<r → r≤1 →
      ∃ (m : ℕ) (R : H n →L[ℂ] (Fin m → ℂ)) (P : (Fin m → ℂ) →L[ℂ] H n),
      ∀ u : W n, J n u ∈ cuspK43 sf → ‖u‖ ≤ 1 →
        dist (J n u) (P (R (J n u))) ≤ M/Y+2*r := by
  obtain ⟨M,⟨v⟩⟩ := cusp sf
  refine ⟨M,v.pos,fun Y hy r hr _ => ?_⟩
  obtain ⟨C,p,g⟩ := atlas sf Y hy
  let s := min 1 (2*r/C)
  have ps : 0<s := lt_min one_pos (by positivity)
  obtain ⟨d⟩ := g s ps (min_le_left _ _)
  refine ⟨d.dim,d.means,d.extend,fun u i j => ?_⟩
  obtain ⟨a,b⟩ := v.pay u i j
  have t := (cuspTail43 (J n u) ht_meas hy a).trans b
  apply (dist_triangle _ (cut43 (J n u) ht ht_meas Y) _).trans
  apply add_le_add
  · rw [le_div_iff₀ (by linarith : 0<Y),mul_comm]
    exact le_of_sq_le_sq t v.pos.le
  · have q := d.estimate u
    rw [abs_of_pos ps] at q
    apply q.trans
    apply (mul_le_of_le_one_right (by positivity : 0 ≤ C*s) j).trans
    rw [mul_comm C]
    exact (le_div_iff₀ p).mp (min_le_right _ _)

theorem compact_j (sf : Squarefree n) :
    IsCompactOperator (ambient sf (MX92.local_data sf)).j := by
  obtain ⟨d⟩ := charts sf
  exact MX92.compact_j sf d

theorem compact_resolvent (sf : Squarefree n) :
    IsCompactOperator (resolvent43 (ambient sf (MX92.local_data sf)).j) :=
  compactResolvent43 (compact_j sf)

def make (sf : Squarefree n) (e : Decay43 n) : MX90.SurfaceData sf :=
  MX92.make sf (charts sf).some e

structure Remaining : Prop where
  decay : ∀ n, Squarefree n → Decay43 n
  gap : Kim43

theorem data (d : Remaining) : MX92.Remaining :=
  ⟨fun _ sf => charts sf,d.decay,d.gap⟩

theorem foundations_of (d : Remaining) : Foundations43 := MX92.foundations_of (data d)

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
  exact MX92.mx_zero (b:=b) (data d) D K R ls w abl bt pv hb hs hd φ flat X shell mask bad bounded
end MX93
