import Joint34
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

abbrev Vec34 (d : ℕ) := EuclideanSpace ℂ (Fin d)
abbrev Op34 (n : ℕ) := Option {p : ℕ // p.Prime ∧ Nat.Coprime n p}
def Atom34 (U : CuspSpace32) (n : ℕ) (h : Bool) (k : ℕ) (G : Field31) :=
  ∃ m p, n=m*p ∧ p.Prime ∧ ∃ b, ∃ F ∈ U m h k,
     ∀ z, pull33 G z = pull33 (dilate31 (next33 b p) F) z

structure Piece34 (U : CuspSpace32) (n : ℕ) (h : Bool) where
  k : ℕ
  ν : ℝ
  d : ℕ
  φ : Vec34 d →ₗ[ℂ] Field31
  mem : ∀ x, φ x ∈ U n h k
  iso : ∀ x y, pet32 (μ33 n) (φ x) (φ y) = ⟪y,x⟫
  coeff : Field31 → Vec34 d
  dual : ∀ G ∈ U n h k, ∀ x, pet32 (μ33 n) G (φ x) = ⟪x,coeff G⟫
  atom : ∀ F, Atom34 U n h k F → Atom34 U n h k (φ (coeff F))
  T : Op34 n → Module.End ℂ (Vec34 d)
  commute : Pairwise (Function.onFun Commute T)
  hecke : ∀ (p : ℕ) [Fact p.Prime] (cp : Nat.Coprime n p) (x : Vec34 d) z,
    pull33 (φ (T (some ⟨p,Fact.out,cp⟩) x)) z = action33 p (φ x) z
  fricke : ∀ hn : n ≠ 0, ∀ x z,
    pull33 (φ x) (W33 hn z) = phase33 h k z * pull33 (φ (T none x)) z

variable {U : CuspSpace32} {n : ℕ} {h : Bool}
namespace Piece34
variable (P : Piece34 U n h)
def K : Submodule ℂ (Vec34 P.d) where
  carrier := {y | ∀ x, Atom34 U n h P.k (P.φ x) → ⟪x,y⟫ = 0}
  zero_mem' := by intro x _;exact inner_zero_right _
  add_mem' := by
    intro x y hx hy z hz
    rw [inner_add_right,hx z hz,hy z hz,zero_add]
  smul_mem' := by
    intro c x hx z hz
    rw [inner_smul_right,hx z hz,mul_zero]

def fits (k : ℕ) := h=true → P.k = k

theorem isNew (a : Cusp33 U) (sf : Squarefree n) (x : P.K) :
    New33 U n h P.k (P.φ x) := by
  refine ⟨P.mem _,?_⟩
  intro m p hn hp b F hf
  have mem : dilate31 (next33 b p) F ∈ U n h P.k := by
    have t := a.up (show Squarefree (m*p) by rwa [← hn]) hp hf b
    rwa [← hn] at t
  rw [P.dual _ mem,← inner_conj_symm]
  have u := x.property _ (P.atom _ ⟨m,p,hn,hp,b,F,hf,fun _ => rfl⟩)
  rw [u,map_zero]

theorem projK {G : Field31} (v : New33 U n h P.k G) : P.coeff G ∈ P.K := by
  intro x hx
  obtain ⟨m,p,e,hp,b,F,hF,t⟩ := hx
  rw [← P.dual _ v.1,← swap33]
  have z := v.2 m p e hp b F hF
  rw [μ33,Ω33,pet33] at z ⊢
  simp_rw [dot33,t]
  exact (congrArg star z).trans (star_zero _)

theorem fitNew (w : ∀ n k l, U n false k = U n false l)
    {k : ℕ} (e : P.fits k) (G : Field31) :
    New33 U n h P.k G ↔ New33 U n h k G := by
  cases h
  · unfold New33
    simp_rw [fun m => w m P.k k]
  · rw [e rfl]
end Piece34

variable {U : CuspSpace32} {n p k : ℕ} {h : Bool} {F G : Field31}

theorem heckeClosure34 (a : Cusp33 U) (sf : Squarefree n)
    [Fact p.Prime] (cp : Nat.Coprime n p) (f : F ∈ U n h k) :
    ∃ H ∈ U n h k, ∀ z, pull33 H z = action33 p F z := by
  have hp := Fact.out (p:=p.Prime)
  have t := (Nat.squarefree_mul cp).mpr ⟨sf,hp.squarefree⟩
  obtain ⟨H,hH,u⟩ := a.trace t (a.forms.go t hp f)
  refine ⟨H,hH,?_⟩
  intro z
  rw [u,Fintype.sum_option,action33]
  congr 1
  · have e : hd33 (gammaRep33 n p none) z = 1 := by simp [hd33,gammaRep33]
    rw [e,a.forms.one,star_one,one_mul]
    change pull33 _ ((1:G33) • z) = _
    rw [one_smul]
  refine Fintype.sum_equiv (perm33 n p) _ _ ?_
  intro i
  obtain ⟨b,hb,m,e⟩ := change33 cp i z
  rw [value33 p F e,a.auto sf f b hb,← m,scalephase33 hp,← mul_assoc,mul_comm (star _),
    unitphase33,one_mul]

theorem hscale34 (a : Forms33 U phase33) (sf : Squarefree n) (f : F ∈ U n h k)
    [Fact p.Prime] {d : ℕ} (hd : d ≠ 0) (cp : Nat.Coprime d p)
    (z : ℍ) : action33 p (dilate31 d F) z = action33 p F (zoom33 hd z) := by
  have hp := Fact.out (p:=p.Prime)
  have hn : (d:ZMod p) ≠ 0 := by
    rw [Ne,ZMod.natCast_eq_zero_iff]
    exact hp.coprime_iff_not_dvd.mp cp.symm
  rw [action33,action33,dildil33,mul_comm p d,← dildil33,zoomval33 hd]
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


theorem wscale34 {A : Field31} (sf : Squarefree (n*p))
    (fa : ∀ z, pull33 F (W33 (left33 sf).ne_zero z) = phase33 h k z * pull33 A z) (z : ℍ) :
    pull33 F (W33 sf.ne_zero z) = phase33 h k z * pull33 (dilate31 p A) z := by
  have nz := right_ne_zero_of_mul sf.ne_zero
  have e : W33 sf.ne_zero z = W33 (left33 sf).ne_zero (zoom33 nz z) := by
    apply UpperHalfPlane.ext
    rw [wcoe33,wcoe33,Nat.cast_mul,mul_assoc];rfl
  rw [e,fa,zoomval33 nz]
  change phase33 _ _ ((p:ℂ)*z) * _ = _
  rw [phase_mul33 nz]



namespace Piece34
variable (P : Piece34 U n h)

theorem wpair (a : Cusp33 U) (sf : Squarefree n) (x y : Vec34 P.d) :
    ⟪P.T none x,P.T none y⟫ = ⟪x,y⟫ := by
  rw [← P.iso,← P.iso,μ33,Ω33,pet33,pet33,flip33 sf (a.forms.st sf (P.mem y) (P.mem x))]
  apply integral_congr_ae
  filter_upwards with z
  rw [dot33,dot33,P.fricke sf.ne_zero,P.fricke sf.ne_zero,star_mul]
  linear_combination -(pull33 (P.φ (P.T none y)) z * star (pull33 (P.φ (P.T none x)) z)) *
    unitphase33 h P.k z

theorem wsymmetric (a : Cusp33 U) (sf : Squarefree n) : (P.T none).IsSymmetric := by
  intro x y
  rw [← P.iso,← P.iso,μ33,Ω33,pet33,pet33,flip33 sf (a.forms.st sf (P.mem y) (P.mem _))]
  apply integral_congr_ae
  filter_upwards with z
  have t := P.fricke sf.ne_zero x (W33 sf.ne_zero z)
  rw [wtwice33,symphase33 sf] at t
  rw [dot33,dot33,P.fricke sf.ne_zero y,t,star_mul,star_star]
  ring

theorem hpair (a : Cusp33 U) [Fact p.Prime] (sf : Squarefree n) (cp : Nat.Coprime n p)
    (x y : Vec34 P.d) :
    pet32 (μ33 (n*p)) (dilate31 p (P.φ x)) (P.φ y) =
    ⟪y,P.T (some ⟨p,Fact.out,cp⟩) x⟫ := by
  have hp := Fact.out (p:=p.Prime)
  have t := (Nat.squarefree_mul cp).mpr ⟨sf,hp.squarefree⟩
  have f := a.forms.go t hp (P.mem x)
  have g := a.forms.stay t hp (P.mem y)
  rw [← P.iso,μ33,μ33,Ω33,Ω33,pet33,pet33,
    unfold33 t (a.forms.st t f g) (a.forms.int t f g)]
  apply integral_congr_ae
  filter_upwards with z
  rw [point33 a.forms t (P.mem x) (P.mem y),dot33,P.hecke p cp]

theorem symmetric (a : Cusp33 U) (sf : Squarefree n) (i : Op34 n) : (P.T i).IsSymmetric := by
  cases i with
  | none => exact P.wsymmetric a sf
  | some i =>
    obtain ⟨p,hp,cp⟩ := i
    let _ : Fact p.Prime := ⟨hp⟩
    intro x y
    have comm : P.T (some ⟨p,hp,cp⟩) (P.T none y) = P.T none (P.T (some ⟨p,hp,cp⟩) y) :=
      DFunLike.congr_fun (P.commute (show (some ⟨p,hp,cp⟩ : Op34 n) ≠ none by simp)) y
    have t := (Nat.squarefree_mul cp).mpr ⟨sf,hp.squarefree⟩
    have j := P.hpair a sf cp (P.T none y) (P.T none x)
    rw [comm,P.wpair a sf] at j
    have q := congrArg (star : ℂ → ℂ) (P.hpair a sf cp x y)
    rw [swap33] at q
    change _ = (starRingEnd ℂ) ⟪_,_⟫ at q
    rw [inner_conj_symm] at q
    rw [← q,← j,
      μ33,Ω33,pet33,pet33,flip33 t (a.forms.st t (a.forms.stay t hp (P.mem _)) (a.forms.go t hp (P.mem _)))]
    apply integral_congr_ae
    filter_upwards with z
    rw [dot33,dot33,wscale34 t (P.fricke sf.ne_zero _),scaleW33 t,P.fricke sf.ne_zero,star_mul]
    linear_combination pull33 (dilate31 p (P.φ (P.T none y))) z * star (pull33 (P.φ (P.T none x)) z) *
      unitphase33 h P.k z
end Piece34

end Spec

end Estimate
end MX19
