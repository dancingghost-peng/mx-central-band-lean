import Final91
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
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

open Matrix.SpecialLinearGroup ModularGroup

def Orb (n : ℕ) (p : ℍ → ℝ) := ∀ g : eff33 n, ∀ z : ℍ, p (g • z) = p z
def fold (n : ℕ) (p : ℍ → ℝ) (z : ℍ) := ∑' g : eff33 n, p (g • z)

theorem orbit (n : ℕ) (p : ℍ → ℝ) : Orb n (fold n p) := by
  intro a z
  unfold fold
  simp_rw [←mul_smul]
  exact (Equiv.mulRight a).tsum_eq (fun g : eff33 n => p (g • z))

theorem hits (n : ℕ) {K : Set ℍ} (h : IsCompact K) :
    ∃ T : Finset (eff33 n), ∀ g : eff33 n, ∀ z ∈ K, g • z ∈ K → g ∈ T := by
  have r : {g : 𝒮ℒ | ((g • ·) '' K ∩ K).Nonempty}.Finite :=
    ProperlyDiscontinuousSMul.finite_disjoint_inter_image h h
  let P (g : 𝒮ℒ) := MulAction.toPermHom 𝒮ℒ ℍ g
  let E : Set (eff33 n) := {g | ((g • ·) '' K ∩ K).Nonempty}
  have u : E.Finite := by
    apply ((r.image P).preimage (f:=fun g : eff33 n => g.val) (Subtype.val_injective.injOn)).subset
    intro g w
    obtain ⟨b,_,v⟩ := repr33 g
    let t : 𝒮ℒ := ⟨mapGL ℝ b,b,rfl⟩
    have j : P t = g.val := Equiv.ext fun z => (v z).symm
    refine ⟨t,?_,j⟩
    have a : (t • · : ℍ → ℍ) = (g • · : ℍ → ℍ) := funext fun z => congrArg (fun a : Equiv.Perm ℍ => a z) j
    change ((t • ·) '' K ∩ K).Nonempty
    rw [a]; exact w
  exact ⟨u.toFinset,fun g z hz hgz => u.mem_toFinset.mpr ⟨g • z,⟨z,hz,rfl⟩,hgz⟩⟩

theorem chart (n : ℕ) (z : ℍ) : ∃ V : Set ℍ, IsOpen V ∧ z ∈ V ∧ IsCompact (closure V) ∧
    ∃ S : Finset (eff33 n), (∀ g, g ∈ S ↔ g • z = z) ∧
      ∀ w ∈ V, ∀ g : eff33 n, g • w ∈ V → g ∈ S := by
  obtain ⟨T,h⟩ := hits n (isCompact_closedBall z 1)
  let S := T.filter (fun g => g • z = z)
  have e (g : eff33 n) : g ∈ S ↔ g • z = z := by
    unfold S
    rw [Finset.mem_filter]
    have t := Metric.mem_closedBall_self (x:=z) zero_le_one
    exact ⟨And.right,fun a => ⟨h g z t (by rw [a];exact t),a⟩⟩
  have q : ∀ᶠ w in 𝓝 z, ∀ g ∈ T, g • z ≠ z → dist w z < dist (g • z) z / 2 := by
    refine (eventually_all_finset T).mpr fun g _ => ?_
    by_cases b : g • z = z
    · exact Eventually.of_forall fun _ i => (i b).elim
    filter_upwards [Metric.ball_mem_nhds z (half_pos (dist_pos.mpr b))] with w hw
    exact fun _ => hw
  obtain ⟨r,a,b⟩ := Metric.mem_nhds_iff.mp q
  refine ⟨Metric.ball z (min 1 r),Metric.isOpen_ball,Metric.mem_ball_self (by positivity),
    (isCompact_closedBall z _).of_isClosed_subset isClosed_closure
      Metric.closure_ball_subset_closedBall,S,e,?_⟩
  intro w hw g hg
  have l := lt_min_iff.mp (Metric.mem_ball.mp hw)
  have v := lt_min_iff.mp (Metric.mem_ball.mp hg)
  have i := h g w l.1.le v.1.le
  apply (e g).mpr
  by_contra ne
  have x := b (Metric.mem_ball.mpr l.2) g i ne
  have y := b (Metric.mem_ball.mpr v.2) g i ne
  have d := dist_triangle (g • z) (g • w) z
  rw [dd36,dist_comm z w] at d
  linarith

theorem local_sum (n : ℕ) {K : Set ℍ} (h : IsCompact K) (z : ℍ) :
    ∃ T : Finset (eff33 n), ∀ p : ℍ → ℝ, (∀ w ∉ K, p w = 0) →
      fold n p =ᶠ[𝓝 z] fun w => ∑ g ∈ T, p (g • w) := by
  obtain ⟨T,q⟩ := hits n (h.union (isCompact_closedBall z 1))
  refine ⟨T,fun p hp => ?_⟩
  filter_upwards [Metric.closedBall_mem_nhds z one_pos] with w hw
  exact tsum_eq_sum fun g i => hp _ (fun v => i (q g w (.inr hw) (.inl v)))

theorem on_chart {S : Finset (eff33 n)} {V : Set ℍ}
    (h : ∀ w ∈ V, ∀ g : eff33 n, g • w ∈ V → g ∈ S)
    {p : ℍ → ℝ} (b : ∀ w ∉ V, p w = 0) {z : ℍ} (hz : z ∈ V) :
    fold n p z = ∑ g ∈ S, p (g • z) :=
  tsum_eq_sum fun g i => b _ (fun a => i (h z hz g a))

theorem orbit_zero (sf : Squarefree n) {z : ℍ} (hz : z ∈ region33 n)
    (g : eff33 n) (v : g • z ∈ region33 n) : g = 1 := by
  obtain ⟨a,ha,eq⟩ := repr33 g
  rw [eq] at v
  apply Subtype.ext
  apply Equiv.ext
  intro w
  change g • w = w
  rw [eq]
  rcases (actual33 sf).unique a ha z hz v with rfl|rfl
  · exact one_smul G33 w
  rw [SL_neg_smul,one_smul]
end MX92
