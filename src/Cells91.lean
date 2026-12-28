import Flow91
open MeasureTheory Filter Set Real
open scoped Topology UpperHalfPlane ENNReal ContDiff MatrixGroups ComplexInnerProductSpace Classical
noncomputable section
namespace MX91
open MX MX18 MX19 MX19.Estimate MX19.Estimate.Spec CongruenceSubgroup
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
variable {n : ℕ} {sf : Squarefree n}

variable {a : ℍ → ℝ}
theorem slice_ae (x : H n) (m : Measurable a) (Y : ℝ) :
    (cut43 x a m Y : ℍ → ℂ) =ᵐ[area43 n] {z : ℍ | a z ≤ Y}.indicator (x : ℍ → ℂ) := by
  unfold cut43
  exact MemLp.coeFn_toLp _

def slice (n : ℕ) (m : Measurable a) (Y : ℝ) : H n →L[ℂ] H n :=
  LinearMap.mkContinuous
    { toFun := fun x => cut43 x a m Y
      map_add' := by
        intro x y
        apply Lp.ext
        refine (slice_ae _ m Y).trans (EventuallyEq.trans ?_ (Lp.coeFn_add _ _).symm)
        filter_upwards [slice_ae x m Y,slice_ae y m Y,Lp.coeFn_add x y] with z u v w
        simp only [Pi.add_apply] at *
        rw [u,v]
        by_cases hz : a z ≤ Y <;> simp [hz]
        exact w
      map_smul' := by
        intro c x
        apply Lp.ext
        refine (slice_ae _ m Y).trans (EventuallyEq.trans ?_ (Lp.coeFn_smul c _).symm)
        filter_upwards [slice_ae x m Y,Lp.coeFn_smul c x] with z u v
        simp only [Pi.smul_apply] at *
        rw [u]
        by_cases hz : a z ≤ Y <;> simp [hz,v] }
    1 (by
      intro x
      rw [one_mul]
      apply Lp.norm_le_norm_of_ae_le
      filter_upwards [slice_ae x m Y] with z e
      change ‖cut43 x a m Y z‖ ≤ _
      rw [e]
      by_cases hz : a z ≤ Y <;> simp [hz])

/-- Finite cells on a compact part of the quotient. The displacement
is proved by integration of a first-order identity on smooth tests. -/
structure Cells {n : ℕ} (m : Measurable a) (Y C r : ℝ) where
  dim : ℕ
  means : H n →L[ℂ] (Fin dim → ℂ)
  extend : (Fin dim → ℂ) →L[ℂ] H n
  flow : Flow n C r
  segments : ∀ p : Probe n, ∃ F, flow.Path p F ∧ F 0 = extend (means p.value) ∧
    F r = slice n m Y p.value

variable {m : Measurable a} {Y C r : ℝ}
def Cells.avg (d : Cells (n:=n) m Y C r) := d.extend.comp d.means
theorem Cells.estimate (d : Cells (n:=n) m Y C r) (u : W n) :
    dist (cut43 (J n u) a m Y) (d.avg (J n u)) ≤ C*|r| * ‖u‖ := by
  have e := closure_eq (((slice n m Y)-d.avg).comp (fst n)) d.flow.T (by
    intro p
    obtain ⟨F,t,v,w⟩ := d.segments p
    rw [d.flow.fundamental p F t,v,w]
    rfl) u
  rw [dist_eq_norm]
  change ‖(((slice n m Y)-d.avg).comp (fst n)) u.val‖ ≤ _
  rw [e]
  exact d.flow.dist_bound _

def Atlas (n : ℕ) (m : Measurable a) : Prop :=
  ∀ Y : ℝ, 1 ≤ Y → ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 0 < r → r ≤ 1 →
    Nonempty (Cells (n:=n) m Y C r)

theorem local_compact (sf : Squarefree n) (d : Local n) (c : Atlas n m)
    (hy : 1 ≤ Y) : TotallyBounded ((fun x => cut43 ((ambient sf d).j x).val a m Y) ''
      Metric.closedBall 0 1) := by
  obtain ⟨D,h,k⟩ := c Y hy
  rw [Metric.totallyBounded_iff]
  intro ε he
  let δ := min 1 (ε/(4*D))
  have e : 0 < δ := lt_min one_pos (by positivity)
  obtain ⟨v⟩ := k δ e (min_le_left _ _)
  have t := (isCompact_closedBall (0 : Fin v.dim → ℂ) ‖v.means‖).image v.extend.continuous
  obtain ⟨s,_,fin,cov⟩ := Metric.finite_approx_of_totallyBounded t.totallyBounded
    (ε/2) (by positivity)
  refine ⟨s,fin,?_⟩
  rintro _ ⟨x,hx,rfl⟩
  have b : ‖x.val‖ ≤ 1 := by rw [Metric.mem_closedBall,dist_zero_right] at hx;exact hx
  have j : ‖J n x.val‖ ≤ 1 := (contract _).trans b
  have u : v.avg (J n x.val) ∈ v.extend '' Metric.closedBall 0 ‖v.means‖ := by
    refine mem_image_of_mem _ ?_
    rw [Metric.mem_closedBall,dist_zero_right]
    exact (v.means.le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg _) j)
  obtain ⟨z,hz⟩ := mem_iUnion.mp (cov u)
  obtain ⟨hz,ez⟩ := mem_iUnion.mp hz
  refine mem_iUnion.mpr ⟨z,mem_iUnion.mpr ⟨hz,?_⟩⟩
  have small : D * |δ| * ‖x.val‖ ≤ ε/4 := by
    rw [abs_of_pos e]
    apply (mul_le_of_le_one_right (by positivity : 0≤D*δ) b).trans
    apply (mul_le_mul_of_nonneg_left (min_le_right (1:ℝ) (ε/(4*D))) h.le).trans
    exact le_of_eq (by field_simp)
  rw [Metric.mem_ball] at ez ⊢
  exact (dist_triangle _ _ _).trans_lt ((add_lt_add_of_le_of_lt
    ((v.estimate x.val).trans small) ez).trans (by linarith))

def ends (sf : Squarefree n) (d : Local n) (c : Atlas n m) (t : CuspFlow sf a C) :
    Truncate43 (ambient sf d).j where
  height := a
  measurable := m
  rellich _ hy := local_compact sf d c hy
  poincare := ⟨C,t.pos,fun u hu => t.pay u.val u.property
    (by rw [Metric.mem_closedBall,dist_zero_right] at hu;exact hu)⟩
end MX91
