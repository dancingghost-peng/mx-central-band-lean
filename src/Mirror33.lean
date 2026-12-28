import Same33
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

variable {U : CuspSpace32} {J : Factors33} {n p k : ℕ} {h : Bool} {F G : Field31}

def Reflect33 (n : ℕ) (h : Bool) (k : ℕ) (F : Field31) :=
  ∀ hn : n ≠ 0, ∃ c : ℂ, ∀ z, pull33 F (W33 hn z) = phase33 h k (z:ℂ) * (c * pull33 F z)

theorem phase_mul33 {d : ℕ} (hd : d ≠ 0) (h : Bool) (k : ℕ) (t : ℂ) :
    phase33 h k (d*t) = phase33 h k t := by
  have e : (d:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd
  simp [phase33,e,star_mul,mul_comm (starRingEnd ℂ t) (d:ℂ),mul_div_mul_left _ _ e]

theorem reflectup33 {q d : ℕ} (sf : Squarefree n) (hq : q ∣ n) (hd : d ∣ n/q)
    (w : Reflect33 q h k F) :
    ∃ e, e ∣ n/q ∧ ∃ c : ℂ, ∀ z, pull33 (dilate31 d F) (W33 sf.ne_zero z) =
      phase33 h k (z:ℂ) * (c * pull33 (dilate31 e F) z) := by
  have nz := sf.ne_zero
  have qz := ne_zero_of_dvd_ne_zero nz hq
  obtain ⟨c,hc⟩ := w qz
  obtain ⟨e,he⟩ := hd
  have eq : n = q*(d*e) := by rw [← he,Nat.mul_div_cancel' hq]
  have u : d*e ≠ 0 := right_ne_zero_of_mul (eq ▸ nz : q*(d*e) ≠ 0)
  have ed := right_ne_zero_of_mul u
  have dd := left_ne_zero_of_mul u
  refine ⟨e,by rw [he];exact dvd_mul_left _ _,c,?_⟩
  intro z
  have t : (d:ℂ) * (W33 nz z:ℂ) = (W33 qz (zoom33 ed z):ℂ) := by
    rw [wcoe33,wcoe33,eq,Nat.cast_mul,Nat.cast_mul]
    change (d:ℂ)*(-1 / _)= -1 / ((q:ℂ)*(e*z))
    field_simp
  rw [value33 d F t,hc,zoomval33 ed]
  change phase33 _ _ ((e:ℂ)*z) * _ = _
  rw [phase_mul33 ed]

theorem mirror33 (a : Forms33 U phase33) [Fact p.Prime] (sf : Squarefree (n*p))
    (f : F ∈ U n h k) (g : G ∈ U n h k) {A B : Field31} (u : A ∈ U n h k)
    (v : B ∈ U n h k) {c : ℂ}
    (fa : ∀ z, pull33 F (W33 (left33 sf).ne_zero z) = phase33 h k z * (c * pull33 A z))
    (gb : ∀ z, pull33 G (W33 (left33 sf).ne_zero z) = phase33 h k z * pull33 B z)
    {l : ℝ} (el : Eigen33 p A l) :
    pet32 (μ33 (n*p)) F (dilate31 p G) =
      ((Real.sqrt p * l:ℝ):ℂ) * pet32 (μ33 n) F G := by
  have ha (z : ℍ) : pull33 F (W33 sf.ne_zero z) =
      phase33 h k z * (c * pull33 (dilate31 p A) z) := by
    have nz := right_ne_zero_of_mul sf.ne_zero
    have e : W33 sf.ne_zero z = W33 (left33 sf).ne_zero (zoom33 nz z) := by
      apply UpperHalfPlane.ext
      rw [wcoe33,wcoe33,Nat.cast_mul,mul_assoc];rfl
    rw [e,fa,zoomval33 nz]
    change phase33 _ _ ((p:ℂ)*z) * _ = _
    rw [phase_mul33 nz]
  have t := mixed33 a sf u v el
  rw [μ33,μ33,Ω33,Ω33,pet33,pet33] at t ⊢
  rw [flip33 sf (a.st sf (a.stay sf Fact.out f) (a.go sf Fact.out g)),
    flip33 (left33 sf) (a.st (left33 sf) f g)]
  have x (z : ℍ) : dot33 F (dilate31 p G) (W33 sf.ne_zero z) =
      c * dot33 (dilate31 p A) B z := by
    rw [dot33,dot33,ha,scaleW33 sf,gb,star_mul]
    linear_combination c * pull33 (dilate31 p A) z * star (pull33 B z) * a.phase h k z
  have y (z : ℍ) : dot33 F G (W33 (left33 sf).ne_zero z) = c * dot33 A B z := by
    rw [dot33,dot33,fa,gb,star_mul]
    linear_combination c * pull33 A z * star (pull33 B z) * a.phase h k z
  simp_rw [x,y,integral_const_mul,t]
  ring

end Spec

end Estimate
end MX19
