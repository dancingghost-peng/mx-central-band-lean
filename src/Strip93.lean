import Reduce93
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

open UpperHalfPlane
def upper : Set ℍ := (𝒟ᵒ : Set ℍ) ∩ {z | 1<z.im}
theorem upper_m : MeasurableSet upper :=
  isOpen_fdo.measurableSet.inter (measurableSet_lt measurable_const continuous_im.measurable)

def slide (a : G33) (t : ℝ) (z : ℍ) := a • (t +ᵥ z)
theorem shift_eq (t : ℝ) : (fun z : ℍ => t +ᵥ z) = affine (point38 t one_pos) := by
  funext z;apply UpperHalfPlane.ext;apply Complex.ext <;>
    simp [coe_vadd,affine,point38]
theorem slide_mp (a : G33) (t : ℝ) : MeasurePreserving (slide a t) := by
  unfold slide
  change MeasurePreserving ((fun z : ℍ => a • z) ∘ fun z : ℍ => t +ᵥ z)
  rw [shift_eq,frame]
  exact (mp33 a).comp (measurePreserving_smul _ _)
theorem slide_emb (a : G33) (t : ℝ) : MeasurableEmbedding (slide a t) := by
  change MeasurableEmbedding ((fun z : ℍ => a • z) ∘ fun z : ℍ => t +ᵥ z)
  rw [shift_eq,frame]
  exact (emb33 a).comp (measurableEmbedding_const_smul _)

theorem high_c (a : G33) (z : ℍ) (v : 1 < z.im) (q : 1 < (a • z).im) :
    a 1 0 = 0 := by
  rw [ModularGroup.im_smul_eq_div_normSq,lt_div_iff₀ (UpperHalfPlane.normSq_denom_pos _ z.im_ne_zero),one_mul] at q
  have h := z.c_mul_im_sq_le_normSq_denom a
  by_contra d
  have b : (1:ℝ) ≤ (a 1 0:ℝ)^2 := by exact_mod_cast (show (1:ℤ) ≤ a 1 0 ^2 by
    rcases lt_or_gt_of_ne d with j|j <;> nlinarith)
  have i : ((a 1 0:ℝ) * z.im)^2 < z.im := h.trans_lt q
  nlinarith [mul_le_mul_of_nonneg_right b (sq_nonneg z.im)]

theorem same (t : ℝ) {x y : ℍ} (u : x ∈ upper) (v : y ∈ upper)
    (a : G33) (h : a • (t +ᵥ x) = t +ᵥ y) : ∀ w : ℍ, a • w = w := by
  have k := high_c a (t +ᵥ x) (by rw [vadd_im];exact u.2) (by rw [h,vadd_im];exact v.2)
  obtain ⟨b,e⟩ := exists_eq_T_zpow_of_c_eq_zero k
  rw [e] at h
  have j := congrArg (fun z : ℍ => z.re) h
  rw [re_T_zpow_smul,vadd_re,vadd_re] at j
  have d : b=0 := by
    obtain ⟨l,r⟩ := abs_lt.mp u.1.2
    obtain ⟨m,s⟩ := abs_lt.mp v.1.2
    have a : (-1:ℝ)<b := by linarith
    have c : (b:ℝ)<1 := by linarith
    norm_cast at a c
    omega
  intro w
  rw [e,d,zpow_zero,one_smul]

theorem disjoint_slide (a : G33) (t : ℝ) (g : eff33 n) {z : ℍ}
    (u : z ∈ slide a t '' upper) (v : g • z ∈ slide a t '' upper) : g=1 := by
  obtain ⟨b,_,h⟩ := repr33 g
  obtain ⟨x,i,rfl⟩ := u
  obtain ⟨y,j,k⟩ := v
  rw [h] at k
  have e := same t i j (a⁻¹*b*a) (by rw [mul_smul,mul_smul,←show slide a t x = a • (t +ᵥ x) by rfl,←k,slide,inv_smul_smul])
  apply Subtype.ext
  apply Equiv.ext
  intro w
  change g • w = w
  rw [h]
  simpa [mul_smul] using congrArg (fun u : ℍ => a • u) (e (a⁻¹ • w))
end MX93
