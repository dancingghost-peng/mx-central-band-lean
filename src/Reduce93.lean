import Final92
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

def cell (a : G33) := (fun z : ℍ => a • z) '' (𝒟ᵒ : Set ℍ)
theorem cell_meas (a : G33) : MeasurableSet (cell a) := (emb33 a).measurableSet_image' isOpen_fdo.measurableSet

def live (z : ℍ) := ∃ a : G33, z ∈ cell a
theorem live_ae : ∀ᵐ z, live z := by
  filter_upwards [start33.cover] with z hz
  obtain ⟨a,_,h⟩ := hz
  exact ⟨a⁻¹,_,h,inv_smul_smul _ _⟩

def tag (z : ℍ) := if h : live z then h.choose else (1:G33)
def base (z : ℍ) := (tag z)⁻¹ • z
theorem tag_spec {z : ℍ} (h : live z) : base z ∈ 𝒟ᵒ := by
  have e : z ∈ cell (tag z) := by rw [tag,dif_pos h];exact h.choose_spec
  obtain ⟨w,u,t⟩ := e
  change tag z • w = z at t
  rw [←show (tag z)⁻¹ • ((tag z) • w) = base z by rw [t];rfl,inv_smul_smul]
  exact u
theorem restore (z : ℍ) : tag z • base z = z := smul_inv_smul _ _
theorem unique {a b : G33} {w v : ℍ} (h : w ∈ 𝒟ᵒ) (e : v ∈ 𝒟ᵒ)
    (r : a • w = b • v) : w = v ∧ ∀ z : ℍ, a • z = b • z := by
  have i : (b⁻¹*a) • w = v := by rw [mul_smul,r,inv_smul_smul]
  have k (z : ℍ) : (b⁻¹*a) • z = z := by
    rcases eq_one_or_neg_one_of_mem_fdo_mem_fdo h (i.symm ▸ e : (b⁻¹*a) • w ∈ 𝒟ᵒ) with t|t
    · rw [t,one_smul]
    rw [t,SL_neg_smul,one_smul]
  refine ⟨(k w).symm.trans i,fun z => ?_⟩
  simpa [mul_smul] using congrArg (fun u : ℍ => b • u) (k z)
theorem chart_eq (a : G33) {w : ℍ} (h : w ∈ 𝒟ᵒ) :
    base (a • w) = w ∧ ∀ z : ℍ, tag (a • w) • z = a • z :=
  unique (tag_spec ⟨a,w,h,rfl⟩) h (restore _)

theorem on_cells {F : Type*} [MeasurableSpace F] (f : ℍ → F) (d : F)
    (out : ∀ z, ¬live z → f z = d) (b : ∀ a : G33, ∃ g : ℍ → F, Measurable g ∧
      ∀ w ∈ 𝒟ᵒ, f (a • w) = g w) : Measurable f := by
  let _ := count33
  intro s hs
  choose g m e using b
  have i : f ⁻¹' s = ((⋃ a, cell a)ᶜ ∩ (fun _ : ℍ => d) ⁻¹' s) ∪
      ⋃ a : G33, (fun z : ℍ => a • z) '' ((𝒟ᵒ : Set ℍ) ∩ g a ⁻¹' s) := by
    ext z
    rw [mem_union,mem_inter_iff,mem_compl_iff,mem_iUnion,mem_iUnion]
    constructor
    · intro hz
      by_cases u : live z
      · obtain ⟨a,w,hw,rfl⟩ := u
        exact .inr ⟨a,w,⟨hw,by change g a w ∈ s;rw [←e a w hw];exact hz⟩,rfl⟩
      exact .inl ⟨u,by change d ∈ s;rw [←out z u];exact hz⟩
    rintro (⟨u,h⟩|⟨a,w,⟨hw,v⟩,rfl⟩)
    · rw [mem_preimage,out _ u];exact h
    rw [mem_preimage,e a w hw];exact v
  rw [i]
  exact (((MeasurableSet.iUnion fun a => cell_meas a).compl).inter
    (measurable_const hs)).union (MeasurableSet.iUnion fun a =>
      (emb33 a).measurableSet_image' (isOpen_fdo.measurableSet.inter (m a hs)))

def ht (z : ℍ) := if live z then (base z).im else (1:ℝ)
theorem ht_cell (a : G33) {z : ℍ} (h : z ∈ 𝒟ᵒ) : ht (a • z) = z.im := by
  rw [ht,if_pos (show live (a • z) from ⟨a,z,h,rfl⟩),(chart_eq a h).1]
theorem ht_meas : Measurable ht := on_cells ht 1 (fun _ h => if_neg h)
  fun a => ⟨_,UpperHalfPlane.continuous_im.measurable,fun _ h => ht_cell a h⟩
theorem ht_low (z : ℍ) : 1/2 < ht z := by
  unfold ht
  split
  · rename_i h; exact high38 ⟨(tag_spec h).1.le,(tag_spec h).2.le⟩
  norm_num
end MX93
