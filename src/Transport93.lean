import Strip93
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

def location (z : ℍ) (t : ℝ) := slide (tag z) t (base z)
def good (z : ℍ) := 1 < ht z
theorem good_m : MeasurableSet {z | good z} := measurableSet_lt measurable_const ht_meas

theorem loc_cell (t : ℝ) (a : G33) {w : ℍ} (h : w ∈ 𝒟ᵒ) :
    location (a • w) t = slide a t w := by
  rw [location,(chart_eq a h).1,slide,slide,(chart_eq a h).2]

def moved (E : ℍ → ℝ) (t : ℝ) (z : ℍ) :=
  {w | good w}.indicator (fun w => E (location w t)) z
variable {E : ℍ → ℝ}
theorem moved_meas (c : Measurable E) (t : ℝ) : Measurable (moved E t) := by
  refine on_cells _ 0 (fun z h => ?_) (fun a => ⟨_,
    (c.comp (slide_mp a t).measurable).indicator
      (measurableSet_lt (f:=fun _ : ℍ => (1:ℝ)) measurable_const UpperHalfPlane.continuous_im.measurable),
      fun w h => ?_⟩)
  · simp [moved,good,ht,h]
  · simp only [moved,good,ht_cell a h,loc_cell t a h,indicator,mem_setOf_eq,Function.comp_apply]
theorem mstable (j : MX92.Orb n E) (t : ℝ) (g : eff33 n) {z : ℍ} (h : live z) :
    moved E t (g • z) = moved E t z := by
  obtain ⟨a,_,d⟩ := repr33 g
  obtain ⟨b,w,v,rfl⟩ := h
  have k : E (slide (a*b) t w) = E (slide b t w) := by
    rw [slide,mul_smul,←d,j];rfl
  rw [d,←mul_smul]
  simp only [moved,good,indicator,ht_cell _ v,loc_cell _ _ v,k,mem_setOf_eq]

theorem slide_bound (sf : Squarefree n) (j : MX92.Orb n E) (m : Measurable E)
    (t : ℝ) (a : G33) :
    (∫⁻ z in slide a t '' upper, ENNReal.ofReal (E z)) ≤ ∫⁻ z, ENNReal.ofReal (E z) ∂area43 n := by
  let D := slide a t '' upper
  have h : MeasurableSet D := (slide_emb a t).measurableSet_image' upper_m
  rw [←lintegral_indicator h,(actual33 sf).domain.lintegral_eq_tsum'',←lintegral_tsum]
  · apply lintegral_mono
    intro z
    dsimp only
    by_cases i : ∃ b : eff33 n, b • z ∈ D
    · obtain ⟨b,k⟩ := i
      rw [tsum_eq_single b,indicator_of_mem k,j]
      intro g ne
      apply indicator_of_notMem
      intro v
      have q := disjoint_slide a t (g*b⁻¹) k (by rw [mul_smul,inv_smul_smul];exact v)
      exact ne (mul_inv_eq_one.mp q)
    have b : ∀ g : eff33 n, g • z ∉ slide a t '' upper := not_exists.mp i
    simp [D,b] 
  exact fun g => ((m.ennreal_ofReal.indicator h).comp (measurable_const_smul g)).aemeasurable

theorem transfer (sf : Squarefree n) :
    ∃ N : ℕ, ∀ E, MX92.Orb n E → Measurable E → ∀ t,
       (∫⁻ z, ENNReal.ofReal (moved E t z) ∂area43 n) ≤
         N * (∫⁻ z, ENNReal.ofReal (E z) ∂area43 n) := by
  obtain ⟨T,h,l⟩ := reps38 sf
  let A := h.toFinset
  refine ⟨A.card,fun F j m t => ?_⟩
  let p (a : G33) (z : ℍ) := (cell a).indicator (fun w => ENNReal.ofReal (moved F t w)) z
  have b (a) : (∫⁻ w, p a w) ≤ ∫⁻ z, ENNReal.ofReal (F z) ∂area43 n := by
    apply le_trans _ (slide_bound sf j m t a)
    unfold p
    rw [lintegral_indicator (cell_meas a),cell,←(mp33 a).setLIntegral_comp_emb (emb33 a),
      ←(slide_mp a t).setLIntegral_comp_emb (slide_emb a t)]
    unfold upper
    rw [inter_comm (𝒟ᵒ : Set ℍ),←Measure.restrict_restrict (measurableSet_lt measurable_const UpperHalfPlane.continuous_im.measurable),
      ←lintegral_indicator (measurableSet_lt measurable_const UpperHalfPlane.continuous_im.measurable)]
    apply le_of_eq
    apply setLIntegral_congr_fun isOpen_fdo.measurableSet
    intro w hw
    simp only [moved,indicator,good,ht_cell a hw,loc_cell t a hw,mem_setOf_eq]
    split <;> simp
  calc
    _ ≤ ∑ a ∈ A, ∫⁻ w, p a w := by
      simp_rw [(actual33 sf).domain.lintegral_eq_tsum'']
      have r (a : G33) (g : eff33 n) : Measurable (fun z : ℍ => p a (g • z)) :=
        (((moved_meas m t).ennreal_ofReal.indicator (cell_meas a)).comp (measurable_const_smul g))
      have q (a : G33) := lintegral_tsum (μ:=area43 n) (fun g => (r a g).aemeasurable)
      change _ ≤ ∑ a ∈ A, ∑' g : eff33 n, ∫⁻ z, p a (g • z) ∂area43 n
      simp_rw [←q]
      rw [←lintegral_finsetSum _ fun a _ => Measurable.ennreal_tsum (r a)]
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_of_ae live_ae] with z hz
      obtain ⟨a,w,v,e⟩ := hz
      obtain ⟨b,bh,bj⟩ := l a
      let g : eff33 n := ⟨_,Subgroup.mem_map.mpr ⟨(a*b⁻¹)⁻¹,(Gamma0 n).inv_mem bj,rfl⟩⟩
      refine le_trans ?_ (Finset.single_le_sum (f:=fun y => ∑' u : eff33 n, p y (u • z))
        (fun _ _ => bot_le) (show b ∈ A from h.mem_toFinset.mpr bh))
      refine le_trans ?_ (ENNReal.le_tsum g)
      have u : g • z ∈ cell b := by
        refine ⟨w,v,?_⟩
        change b • w = (a*b⁻¹)⁻¹ • z
        change a • w = z at e
        rw [←e];simp [mul_smul]
      change _ ≤ (cell b).indicator (fun w => ENNReal.ofReal (moved F t w)) (g • z)
      rw [indicator_of_mem u,mstable j t g ⟨a,w,v,e⟩]
    _ ≤ ∑ _a ∈ A, ∫⁻ z, ENNReal.ofReal (F z) ∂area43 n := Finset.sum_le_sum fun a _ => b a
    _ = _ := by rw [Finset.sum_const,nsmul_eq_mul]
end MX93
