import Frame96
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


def eis (N : ℕ) (g : ℂ → ℂ) (x y : ℕ) :=
  ∑ M : DivAt N, ∫ u : ℝ, g u * principal42 M u x * star (principal42 M u y) / (2*π)

theorem eis_eq (sf : Squarefree N) (g : ℂ → ℂ) (x y : ℕ) :
    cont42 (fixedLine42 N) g x y = eis N g x y := by
  unfold cont42 eis
  refine Finset.sum_congr rfl fun M _ => ?_
  apply integral_congr_ae
  filter_upwards with u
  rw [lineSum42,channels_one sf M,Finset.sum_singleton,if_pos rfl]
  simp only [fixedLine42,one_mul]

theorem finite_geom {H : ℝ → ℂ} (v : Geometric42 H) (hx : 0<x) (hy : 0<y) :
    GeomSum42 N sg H x y (geometricSide N (klSigned sg) H x y) := by
  obtain ⟨_,K,c,e,z⟩ := v
  have p : Tendsto (fun a : ℕ => Real.sqrt ((x:ℝ)*y)/a) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have u : (0 : ℝ) ∈ Kᶜ := fun m => lt_irrefl (0:ℝ) (e m)
  obtain ⟨L,j⟩ := eventually_atTop.1 (p.eventually (c.isClosed.isOpen_compl.mem_nhds u))
  unfold GeomSum42 geometricSide
  apply Summable.hasSum
  apply summable_of_ne_finset_zero (s:=Finset.range L)
  intro a ha
  have t := j a (not_lt.mp (mt Finset.mem_range.mpr ha))
  split
  next w =>
    have m := w.1
    rw [z _ (by positivity) t,mul_zero]
  · rfl

/-- Scalar trace equalities in natural spectral order. No summability of
an enumerated cusp family, operator norm or shifted estimate is assumed. -/
def BK14 := ∀ N, Squarefree N → ∀ a : Family N, a.Valid →
  ∀ g, Spectral42 g → ∀ x y : ℕ, 0<x → 0<y → ∃ G,
    GeomSum42 N 1 (positiveJ42 g) x y G ∧
    Tendsto (a.part false (fwd g) x y) atTop
      (𝓝 ((if x=y then ∫ u, mu31 g u else 0) + G - eis N g x y))

def BK19 := ∀ N, Squarefree N → ∀ a : Family N, a.Valid →
  ∀ sg : ℤ, sg=1 ∨ sg= -1 → ∀ H, Geometric42 H → ∀ x y : ℕ, 0<x → 0<y →
    Tendsto (fun U => ∑ h : Bool, a.part h (back H sg h) x y U) atTop
      (𝓝 (geometricSide N (klSigned sg) H x y - eis N (fun u => mell42 H (waveKernel sg u)) x y))

theorem ordered {w : Tag → ℂ} (hx : 0<x) (hy : 0<y) (d : Bound s N h w) :
    Tendsto ((physical s N).part h w x y) atTop (𝓝 (∑' i, term s N h w x y i)) := by
  refine ((abs_sum d hx hy).hasSum.comp (exhausts s N h)).congr' ?_
  refine Eventually.of_forall fun U => ?_
  change (∑ i ∈ exhaust s N h U, term s N h w x y i) =
    ∑ i ∈ rows s N h U, entry s N h w x y i
  rw [truncate s N h U _ (fun i e => by simp [MX90.term,e])]
  exact Finset.sum_congr rfl fun i hi => if_pos (live hi)
end MX96
