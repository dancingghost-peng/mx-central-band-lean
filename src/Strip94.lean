import Final93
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
variable {d x : ℝ} {k : ℤ} {u v w : ℝ → ℂ}

open UpperHalfPlane MX93
def high (n : ℕ) := {z : ℍ | z.re ∈ Ioc (0:ℝ) n ∧ 1 < z.im}
theorem line_cover (n : ℕ) (a : G33) :
    ∃ I : Finset ℝ, (fun z : ℍ => a • z) '' high n ⊆ ⋃ t ∈ I, slide a t '' upper := by
  obtain ⟨I,h⟩ := (isCompact_Icc (a:=(0:ℝ)) (b:=(n:ℝ))).elim_finite_subcover
    (fun t : ℝ => Metric.ball t (1/2)) (fun _ => Metric.isOpen_ball)
    (fun t _ => mem_iUnion.mpr ⟨t,Metric.mem_ball_self (by norm_num)⟩)
  refine ⟨I,?_⟩
  rintro _ ⟨z,⟨hx,hy⟩,rfl⟩
  obtain ⟨t,ht,he⟩ := mem_iUnion₂.mp (h (Ioc_subset_Icc_self hx))
  rw [Metric.mem_ball,Real.dist_eq] at he
  let w : ℍ := (-t) +ᵥ z
  have m : 1<w.im := by rw [show w.im=z.im by simp [w]];exact hy
  have i : 1 < Complex.normSq (w:ℂ) := by
    rw [Complex.normSq_apply]
    change 1 < w.re*w.re+w.im*w.im
    nlinarith [sq_nonneg w.re]
  have j : |w.re| < 1/2 := by simpa [w,vadd_re,sub_eq_add_neg,add_comm] using he
  exact mem_iUnion₂.mpr ⟨t,ht,w,⟨⟨i,j⟩,m⟩,by simp [slide,w]⟩

theorem strip (sf : Squarefree n) (a : G33) (b : Autom33 n false 0 f)
    (c : Continuous f) (m : MemLp f 2 (area43 n)) :
    IntegrableOn (fun z => ‖Slash33 false 0 a f z‖^2) (high n) := by
  let E := fun z => ‖f z‖ ^ 2
  have o : MX92.Orb n E := by
    intro g w
    obtain ⟨r,h,e⟩ := repr33 g
    rw [e];simp only [E,stable36 b r h]
  have j : Continuous E := c.norm.pow 2
  have i : Integrable E (area43 n) := m.integrable_norm_pow (by decide)
  have r (t : ℝ) : IntegrableOn E (slide a t '' upper) := by
    refine ⟨j.aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun z => sq_nonneg _)]
    exact (slide_bound sf o j.measurable t a).trans_lt ((hasFiniteIntegral_iff_ofReal (f:=E) (Eventually.of_forall fun z => sq_nonneg _)).mp i.hasFiniteIntegral)
  obtain ⟨I,h⟩ := line_cover n a
  have k : IntegrableOn E ((fun z : ℍ => a • z) '' high n) :=
    (integrableOn_finset_iUnion.mpr (fun t (_ : t ∈ I) => r t)).mono_set h
  rw [show (fun z => ‖Slash33 false 0 a f z‖^2) = E ∘ (fun z : ℍ => a • z)
    by funext z;simp [E,Slash33,phase33]]
  exact ((mp33 a).integrableOn_image (emb33 a)).mp k

theorem plane_pt (f : ℍ → ℂ) (x : ℝ) (p : 0 < y) :
    plane40 f (pt40 x y) = line38 f p x := by
  simp [plane40,pt40,pair40,coord37,p,line38,point38]

def row (f : ℍ → ℂ) (y : ℝ) (x : ℝ) := plane40 f (pt40 x y)
def mass (n : ℕ) (f : ℍ → ℂ) (y : ℝ) :=
  (1 / y^2) * ∫ x in Ioc (0:ℝ) n, ‖row f y x‖^2

theorem mass_int (i : IntegrableOn (fun z => ‖f z‖^2) (high n)) :
    IntegrableOn (mass n f) (Ioi 1) := by
  let F := fun z : Domain32 => ‖row f z.2 z.1‖^2
  have j : Integrable F (hyp32 (xy33 '' high n)) := by
    apply ((transport33 _).integrable_comp_emb embed33).mp
    have h : F ∘ xy33 = fun z : ℍ => ‖f z‖ ^ 2 := by
      funext z
      change ‖plane40 f (pt40 z.re z.im)‖^2 = _
      rw [plane_pt f z.re z.im_pos]
      rfl
    rw [h];exact i
  have r : xy33 '' high n = Ioc (0:ℝ) n ×ˢ Ioi (1:ℝ) := by
    apply Subset.antisymm
    · rintro _ ⟨z,h,rfl⟩;exact h
    intro z h
    have p : 0 < z.2 := zero_lt_one.trans h.2
    exact ⟨point38 z.1 p,h,rfl⟩
  rw [r,hyp32,integrable_withDensity_iff_integrable_smul'
    (by fun_prop) (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
    Measure.volume_eq_prod,←Measure.prod_restrict] at j
  have a := j.integral_prod_right
  have pos (z : ℝ) : 0 ≤ 1 / z^2 := by positivity
  simp only [ENNReal.toReal_ofReal (pos _),smul_eq_mul,F,integral_const_mul] at a
  exact a

theorem small_values {M : ℝ → ℝ} (h : IntegrableOn M (Ioi 1)) (A ε : ℝ) (e : 0 < ε) :
    ∃ s ≥ A, 1 < s ∧ M s < ε := by
  by_contra! r
  let B := max A 1
  have i := h.mono_set (show Ioi B ⊆ Ioi 1 from Ioi_subset_Ioi (le_max_right _ _))
  have u : IntegrableOn (fun _ => ε) (Ioi B) := by
    apply i.mono' aestronglyMeasurable_const
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have k : B < s := hs
    rw [Real.norm_of_nonneg e.le]
    exact r s ((le_max_left A 1).trans k.le) ((le_max_right A 1).trans_lt k)
  have z := (integrableOn_const_iff (C:=ε)).mp u
  simp [e.ne'] at z
end MX94
