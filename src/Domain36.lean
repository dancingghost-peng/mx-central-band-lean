import Normal36
open Finset
open MeasureTheory Real FourierTransform
open scoped FourierTransform ContDiff
noncomputable section
namespace MX19
set_option autoImplicit false
set_option maxHeartbeats 2200000
open MX18
open Filter
open MX
open scoped Classical
namespace Estimate


namespace Spec
open Set

open scoped Topology
open scoped MatrixGroups UpperHalfPlane Modular Pointwise
open CongruenceSubgroup ModularGroup
open scoped ComplexInnerProductSpace
open Module
variable {R : Ambient33} {m n p q r l k : ℕ} {h : Bool} {F G : Field31} {g b : G33} {f : ℍ → ℂ}

structure Normal36 (n : ℕ) (T : ℍ → ℍ) : Prop where
  mp : MeasurePreserving T
  emb : MeasurableEmbedding T
  sq : ∃ a ∈ Gamma0 n, ∀ z, T (T z) = a • z
  nor : ∀ g ∈ Gamma0 n, ∃ b ∈ Gamma0 n, ∀ z, T (g • z) = b • T z

namespace Normal36
variable {T : ℍ → ℍ} (u : Normal36 n T)
include u
theorem fd (sf : Squarefree n) : FD33 n (T '' region33 n) where
  meas := u.emb.measurableSet_image.mpr (actual33 sf).meas
  cover := by
    filter_upwards [u.mp.quasiMeasurePreserving.ae (actual33 sf).cover] with z hz
    obtain ⟨a,ha,t⟩ := u.sq
    obtain ⟨g,hg,h⟩ := hz
    obtain ⟨b,hb,e⟩ := u.nor g hg
    exact ⟨b*a,(Gamma0 n).mul_mem hb ha,_,h,by rw [e,t,mul_smul]⟩
  unique := by
    rintro g hg _ ⟨z,hz,rfl⟩ ⟨y,hy,e⟩
    obtain ⟨a,ha,t⟩ := u.sq
    obtain ⟨b,hb,he⟩ := u.nor g hg
    let c := a⁻¹*b*a
    have hc := (Gamma0 n).mul_mem ((Gamma0 n).mul_mem ((Gamma0 n).inv_mem ha) hb) ha
    have m : c • z ∈ region33 n := by
      have w := congrArg T e
      rw [t,he,t] at w
      unfold c
      rwa [mul_smul,mul_smul,← w,inv_smul_smul]
    have cfix (x : ℍ) : c • x = x := by
      rcases (actual33 sf).unique c hc z hz m with h|h
      · rw [h,one_smul]
      rw [h,SL_neg_smul,one_smul]
    have fix (w : ℍ) : g • w = w := by
      apply u.emb.injective
      rw [he]
      have v := congrArg (fun z : ℍ => a • z) (cfix (a⁻¹ • T w))
      dsimp only [c] at v
      rwa [mul_smul,smul_inv_smul,mul_smul,smul_inv_smul] at v
    let x : ℍ := ⟨2*Complex.I,by simp⟩
    have hx : x ∈ 𝒟ᵒ := by
      change 1 < Complex.normSq (2*Complex.I) ∧ |(2*Complex.I).re| < 1/2
      norm_num [Complex.normSq_apply]
    exact eq_one_or_neg_one_of_mem_fdo_mem_fdo hx (by rw [fix];exact hx)

theorem integral (sf : Squarefree n) {w : ℍ → ℂ} (st : Stable33 n w) :
    ∫ z in region33 n, w z = ∫ z in region33 n, w (T z) := by
  rw [(actual33 sf).eq (u.fd sf) st]
  exact u.mp.setIntegral_image_emb u.emb _ _
end Normal36

theorem AL36.geometry (u : AL36 n q g) : Normal36 n (map36 u.nz g) := by
  have e : map36 u.nz g = (fun z : ℍ => g • z) ∘ (W33 (one_ne_zero : (1:ℕ) ≠ 0) ∘ W33 u.nz) := by
    funext z
    simp only [Function.comp_apply,map36]
    congr 1
    apply UpperHalfPlane.ext
    rw [wcoe33,wcoe33,Nat.cast_one]
    change (q:ℂ)*z = _
    field_simp
  refine ⟨by rw [e];exact (mp33 g).comp ((wmp33 _).comp (wmp33 _)),
    by rw [e];exact (emb33 g).comp ((wemb33 _).comp (wemb33 _)),?_,?_⟩
  · obtain ⟨c,_,hc,t⟩ := u.companion
    refine ⟨g*c,hc,fun z => ?_⟩
    change g • zoom33 u.nz (map36 u.nz g z) = _
    rw [(t z).1,mul_smul]
  intro b hb
  obtain ⟨c,hc,w,_⟩ := u.normal hb
  exact ⟨c,hc,w⟩

theorem actPet36 (u : AL36 n q g) (a : Regular33 R) (sf : Squarefree n)
    (v : F ∈ atLevel33 R n h k) (w : G ∈ atLevel33 R n h k)
    {A B : Field31} (e : pull33 A = act36 u.nz g h k (pull33 F))
    (t : pull33 B = act36 u.nz g h k (pull33 G)) :
    pet32 (μ33 n) F G = pet32 (μ33 n) A B := by
  rw [μ33,Ω33,pet33,pet33,u.geometry.integral sf ((cusp33 a).forms.st sf v w)]
  apply integral_congr_ae
  filter_upwards with z
  rw [dot33,dot33,e,t,act36,act36,Slash33,Slash33,star_mul,star_star,map36]
  linear_combination -(pull33 F (g • zoom33 u.nz z) * star (pull33 G (g • zoom33 u.nz z))) *
    unitphase33 h k (hd33 g (zoom33 u.nz z))

end Spec

end Estimate
end MX19
