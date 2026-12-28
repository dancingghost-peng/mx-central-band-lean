import Scalar96
import Decay96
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


theorem pos (b : BK14) (d : Ready42 s) (sf : Squarefree N)
    {C : ℝ} (r : (Tab s N false).modes.D47 C (allowance 1)) : Forward s N := by
  intro g hg x y hx hy
  obtain ⟨G,o,T⟩ := b N sf _ (certify d sf) g hg x y hx hy
  have z := budget (smallFront hg s N) r
  have e : forwardTerms s N g x y = MX90.term s N false (fwd g) x y := by
    funext i
    simp only [forwardTerms,MX90.term,entry,key,fwd,discrete42,twistSign42,
      Bool.false_eq_true,if_false,if_true,one_mul,MX90.row,mul_assoc]
  refine ⟨G,_,o,(show HasSum _ (∑' i, MX90.term s N false (fwd g) x y i) from by rw [e];exact (abs_sum z hx hy).hasSum),?_⟩
  rw [eis_eq sf]
  exact (eq_sub_iff_add_eq.mp (tendsto_nhds_unique (ordered hx hy z) T))

theorem neg (b : BK19) (k : CompactBessel) (d : Ready42 s) (sf : Squarefree N)
    (e : sg=1 ∨ sg= -1) {C : ℝ} (r : ∀ h, (Tab s N h).modes.D47 C (allowance 1)) :
    Reverse s N sg := by
  intro H v x y hx hy
  have T := b N sf _ (certify d sf) sg e H v x y hx hy
  have g := fun h => budget (smallBack k v e s N h) (r h)
  have j : Summable (allTerms s N sg H x y) := by
    apply Summable.of_norm
    apply (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr
    exact ⟨fun h => (abs_sum (g h) hx hy).norm,(hasSum_fintype _).summable⟩
  have p : Summable (reverseTerms s N sg H x y) := by
    unfold reverseTerms
    simp_rw [back_eq]
    exact j.subtype _
  refine ⟨_,_,finite_geom v hx hy,p.hasSum,?_⟩
  have t := tendsto_finsetSum (s:=Finset.univ)
    (fun h _ => ordered hx hy (g h))
  rw [eis_eq sf]
  unfold reverseTerms
  rw [joined s N sg H hx hy g,tsum_fintype]
  exact eq_sub_iff_add_eq.mp (tendsto_nhds_unique t T)
end MX96
