import Mixed33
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

def zoom33 {d : ℕ} (hd : d ≠ 0) (z : ℍ) : ℍ :=
  ⟨(d:ℂ)*z,by simp;exact mul_pos (by positivity) z.im_pos⟩

theorem zoomval33 {d : ℕ} (hd : d ≠ 0) (F : Field31) (z : ℍ) :
    pull33 (dilate31 d F) z = pull33 F (zoom33 hd z) := value33 d F rfl
variable {U : CuspSpace32} {J : Factors33} {n p k : ℕ} {h : Bool} {F G : Field31}

theorem transval33 (a : Forms33 U phase33) (sf : Squarefree n)
    (f : F ∈ U n h k) {z w : ℍ} (m : ℤ) (e : (z:ℂ) = (w:ℂ)+m) :
    pull33 F z = pull33 F w := by
  let b : G33 := ⟨!![1,m;0,1],by simp [Matrix.det_fin_two]⟩
  have hb : b ∈ Gamma0 n := gamma33.mpr (dvd_zero _)
  have hd (v : ℍ) : hd33 b v = 1 := by simp [hd33,b]
  have eq : z = b • w := by
    apply UpperHalfPlane.ext
    rw [sl33,hd,e]
    change _ = (((1:ℤ):ℂ)*w+m)/1
    simp
  rw [eq,a.auto sf f _ hb,hd,a.one,one_mul]

theorem eigenup33 (a : Forms33 U phase33) (sf : Squarefree n) (f : F ∈ U n h k)
    [Fact p.Prime] {d : ℕ} (hd : d ≠ 0) (cp : Nat.Coprime d p)
    {l : ℝ} (hf : Eigen33 p F l) : Eigen33 p (dilate31 d F) l := by
  have hp := Fact.out (p:=p.Prime)
  have hn : (d:ZMod p) ≠ 0 := by
    rw [Ne,ZMod.natCast_eq_zero_iff]
    exact hp.coprime_iff_not_dvd.mp cp.symm
  intro z
  rw [zoomval33 hd,← hf,action33,action33,dildil33,mul_comm p d,← dildil33,zoomval33 hd]
  congr 1
  refine Fintype.sum_equiv (Equiv.mulLeft₀ (d:ZMod p) hn) _ _ ?_
  intro i
  let j := (d:ZMod p)*i
  have t : (p:ℤ) ∣ (d:ℤ)*i.val-j.val := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [ZMod.natCast_zmod_val,ZMod.natCast_zmod_val,sub_eq_zero]
  obtain ⟨m,hm⟩ := t
  have u := congrArg (fun x:ℤ => (x:ℂ)) hm
  push_cast at u
  rw [zoomval33 hd]
  apply transval33 a sf f m
  change (d:ℂ)*(((z:ℂ)+i.val)/p) = ((d*z+j.val:ℂ)/p)+m
  have nz := hp.ne_zero
  field_simp
  linear_combination u

theorem swap33 (n : ℕ) (F G : Field31) :
    star (pet32 (μ33 n) G F) = pet32 (μ33 n) F G := by
  rw [μ33,Ω33,pet33,pet33]
  refine (integral_conj (f:=dot33 G F) (μ:=volume.restrict (region33 n))).symm.trans ?_
  apply integral_congr_ae
  filter_upwards with z
  change star (dot33 G F z) = _
  rw [dot33,dot33,star_mul,star_star]

end Spec

end Estimate
end MX19
