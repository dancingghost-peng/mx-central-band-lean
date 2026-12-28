import Natural92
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

variable {f g : ℂ → ℝ}

structure Reg (n : ℕ) (f : ℂ → ℝ) : Prop where
  sm : Sm f
  orb : Orb n (onH37 f)
  supp : ∃ K : Set ℍ, IsCompact K ∧ ∀ z : ℍ, f z ≠ 0 → ∃ b : eff33 n, b • z ∈ K

theorem Reg.bdd (a : Reg n f) : ∃ A : ℝ, ∀ z : ℍ, |f z| ≤ A := by
  obtain ⟨K,h,u⟩ := a.supp
  obtain ⟨C,c⟩ := h.exists_bound_of_continuousOn a.sm.cont.continuousOn
  refine ⟨max C 0,fun z => ?_⟩
  by_cases d : f z = 0
  · rw [d,abs_zero];exact le_max_right _ _
  obtain ⟨b,i⟩ := u _ d
  have t := c _ i
  rw [a.orb b z] at t
  exact t.trans (le_max_left _ _)

theorem Reg.mul (a : Reg n f) (b : Reg n g) : Reg n (fun x => f x*g x) := by
  obtain ⟨K,h,v⟩ := a.supp
  exact ⟨a.sm.mul b.sm,fun t z => congrArg₂ (·*·) (a.orb t z) (b.orb t z),
    K,h,fun z hz => v _ (left_ne_zero_of_mul hz)⟩

theorem Reg.lp (a : Reg n f) : Reg n (laplace37 f) := by
  refine ⟨a.sm.lp,fun g z => (natural a.sm a.sm g (fun w => (a.orb g w).symm) z).symm,?_⟩
  obtain ⟨K,h,t⟩ := a.supp
  refine ⟨K,h,fun z hz => ?_⟩
  by_contra b
  obtain ⟨T,q⟩ := hits n (h.union (isCompact_closedBall z 1))
  have v : ∀ᶠ w in 𝓝 z, ∀ g ∈ T, g • w ∉ K := by
    refine (eventually_all_finset T).mpr fun g _ => ?_
    exact (eff_cont g).continuousAt (h.isClosed.isOpen_compl.mem_nhds
      (show g • z ∈ Kᶜ from fun i => b ⟨g,i⟩))
  have u : f =ᶠ[𝓝 (z:ℂ)] fun _ => 0 := by
    have y : ∀ᶠ w : ℍ in 𝓝 z, f w = 0 := by
      filter_upwards [v,Metric.closedBall_mem_nhds z one_pos] with w j m
      by_contra ne
      obtain ⟨g,i⟩ := t w ne
      exact j g (q g w (.inr m) (.inl i)) i
    rw [←UpperHalfPlane.isOpenEmbedding_coe.map_nhds_eq z]
    exact eventually_map.mpr y
  have j (w : ℂ) : partial37 w (fun _ => 0) = fun _ => 0 := by funext; simp [partial37]
  apply hz
  rw [eqlp u,laplace37,j,j,j,j]
  ring

def project (n : ℕ) (f : ℂ → ℝ) := wrap (fold n (onH37 f))
def Compact (f : ℂ → ℝ) := HasCompactSupport (onH37 f)
theorem projected (n : ℕ) (a : Sm f) (h : Compact f) : Reg n (project n f) := by
  refine ⟨?_,by rw [project,wrap_fn];exact orbit _ _,tsupport (onH37 f),h,?_⟩
  · intro x hx
    let z : ℍ := ⟨x,hx⟩
    obtain ⟨T,t⟩ := local_sum n h z
    let v (g : eff33 n) := wrap (fun w => f (g • w : ℍ))
    have e : fold n (onH37 f) =ᶠ[𝓝 z] onH37 (fun y => ∑ g ∈ T, v g y) := by
      apply (t _ (fun _ => image_eq_zero_of_notMem_tsupport)).trans
      filter_upwards with w
      simp [onH37,v]
    refine ContDiffAt.congr_of_eventuallyEq ?_ (lift_eq e)
    exact ContDiffAt.sum fun g _ => sm_move a g _ hx
  intro z j
  rw [project,wrap_val] at j
  by_contra u
  apply j
  have b (g : eff33 n) : onH37 f (g • z) = 0 :=
    image_eq_zero_of_notMem_tsupport (fun hz => u ⟨g,hz⟩)
  simp [fold,b]

theorem Reg.dgrad (a : Reg n f) :
    ∃ B : ℝ, ∀ z : ℍ, |z.im*partial37 1 f z|≤B ∧ |z.im*partial37 Complex.I f z|≤B := by
  obtain ⟨U,h⟩ := a.bdd
  obtain ⟨V,j⟩ := a.lp.bdd
  obtain ⟨T,l⟩ := (a.mul a).lp.bdd
  refine ⟨U*V+T+1,fun z => ?_⟩
  have t := product a.sm a.sm z
  unfold pair at t
  have q : f z * laplace37 f z ≤ U*V :=
    (le_abs_self _).trans (by rw [abs_mul];exact mul_le_mul (h z) (j z) (abs_nonneg _) ((abs_nonneg _).trans (h z)))
  have r := abs_le.mp (l z)
  have v := (abs_nonneg _).trans (l z)
  constructor <;> rw [abs_le] <;> constructor <;>
    nlinarith [sq_nonneg (z.im*partial37 1 f z),sq_nonneg (z.im*partial37 Complex.I f z),
      sq_nonneg (z.im*partial37 1 f z+1),sq_nonneg (z.im*partial37 Complex.I f z+1),
      sq_nonneg (z.im*partial37 1 f z-1),sq_nonneg (z.im*partial37 Complex.I f z-1)]
end MX92
