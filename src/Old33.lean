import Trace33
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

theorem divstep33 {r p d : ℕ} (hp : p.Prime) (hd : d ∣ r*p) :
    ∃ b e, e ∣ r ∧ d = next33 b p * e := by
  by_cases h : p ∣ d
  · obtain ⟨e,rfl⟩ := h
    rw [mul_comm r p] at hd
    exact ⟨true,e,Nat.dvd_of_mul_dvd_mul_left hp.pos hd,rfl⟩
  exact ⟨false,d,(hp.coprime_iff_not_dvd.mpr h).symm.dvd_mul_right.mp hd,(one_mul d).symm⟩

theorem stepdvd33 {n p q d : ℕ} (hq : q ∣ n) (hd : d ∣ n/q) (b : Bool) :
    next33 b p * d ∣ n*p/q := by
  apply (Nat.dvd_div_iff_mul_dvd (hq.trans (dvd_mul_right _ _))).mpr
  rw [show q*(next33 b p*d)=q*d*next33 b p by ring]
  exact Nat.mul_dvd_mul ((Nat.dvd_div_iff_mul_dvd hq).mp hd)
    (by cases b;exact one_dvd _;exact dvd_refl _)

theorem fullind33 {q : ℕ} {P : ℕ → Prop} (one : Squarefree q → P 1)
    (step : ∀ r p, Squarefree (q*r*p) → p.Prime → P r → P (r*p))
    {r : ℕ} (sf : Squarefree (q*r)) : P r := by
  refine sqind33 (P:=fun m => Squarefree (q*m) → P m)
    (fun h => one (left33 h)) ?_ (sf.squarefree_of_dvd (dvd_mul_left r q)) sf
  intro m p _ hp ih h
  rw [← mul_assoc] at h
  exact step m p h hp (ih (left33 h))
variable {U : CuspSpace32} {J : Factors33} {n p k : ℕ} {h : Bool} {F G : Field31}

theorem old33 (a : Forms33 U J) {r : ℕ} (sf : Squarefree (n*r))
    (f : F ∈ U n h k) : ∀ d, d ∣ r → dilate31 d F ∈ U (n*r) h k := by
  refine fullind33 (q:=n) (P:=fun m => ∀ d, d ∣ m → dilate31 d F ∈ U (n*m) h k) ?_ ?_ sf
  · intro _ d hd
    rwa [Nat.eq_one_of_dvd_one hd,dilone33,mul_one]
  intro m p t hp ih d hd
  obtain ⟨b,e,he,rfl⟩ := divstep33 hp hd
  rw [← dildil33,← mul_assoc]
  exact a.up t hp (ih _ he) b

theorem old_at33 (a : Forms33 U J) (sf : Squarefree n) {q : ℕ} (hq : q ∣ n)
    (f : F ∈ U q h k) {d : ℕ} (hd : d ∣ n/q) : dilate31 d F ∈ U n h k := by
  have e := Nat.mul_div_cancel' hq
  have t := old33 a (show Squarefree (q*(n/q)) by rwa [e]) f d hd
  rwa [e] at t

def New33 (U : CuspSpace32) (n : ℕ) (h : Bool) (k : ℕ) (G : Field31) :=
  G ∈ U n h k ∧ ∀ m p, n=m*p → p.Prime → ∀ b, ∀ F ∈ U m h k,
    pet32 (μ33 n) (dilate31 (next33 b p) F) G = 0

structure Primitive33 (s : Seeds32) (U : CuspSpace32) : Prop where
  member : ∀ {n}, Squarefree n → ∀ {h k f}, rightWeight32 s n h k f → (s n h).F f ∈ U n h k
  norm : ∀ {n}, Squarefree n → ∀ {h f}, keep32 s n h f →
    pet32 (μ33 n) ((s n h).F f) ((s n h).F f) = 1
  total : ∀ {n}, Squarefree n → ∀ {h k G}, New33 U n h k G →
    (∀ f, rightWeight32 s n h k f → pet32 (μ33 n) ((s n h).F f) G = 0) →
    pet32 (μ33 n) G G = 0

theorem nullpair33 (a : Forms33 U J) (sf : Squarefree n) (g : G ∈ U n h k)
    (e : pet32 (μ33 n) G G = 0) (F : Field31) (_ : F ∈ U n h k) : pet32 (μ33 n) F G = 0 := by
  rw [μ33,Ω33,pet33] at e ⊢
  have t := a.int sf g g
  have m : ∀ z, (dot33 G G z).re = ‖pull33 G z‖^2 := by
    intro z
    simp [dot33,Complex.mul_conj,Complex.sq_norm]
  have he : ∫ z in region33 n, (dot33 G G z).re = 0 :=
    (integral_re t).trans (congrArg Complex.re e)
  have j : ∀ᵐ z ∂volume.restrict (region33 n), 0 ≤ (dot33 G G z).re :=
    Eventually.of_forall (fun z => by rw [m];positivity)
  have q := (integral_eq_zero_iff_of_nonneg_ae j t.re).mp he
  refine integral_eq_zero_of_ae ?_
  filter_upwards [q] with z hz
  change (dot33 G G z).re = 0 at hz
  rw [m] at hz
  have u : pull33 G z = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hz)
  simp [dot33,u]

end Spec

end Estimate
end MX19
