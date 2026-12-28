import Core91
open MeasureTheory Filter Set Real
open scoped Topology UpperHalfPlane ENNReal ContDiff MatrixGroups ComplexInnerProductSpace Classical
noncomputable section
namespace MX91
open MX MX18 MX19 MX19.Estimate MX19.Estimate.Spec CongruenceSubgroup
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
variable {n : ℕ} {sf : Squarefree n}

structure Local (n : ℕ) : Prop where
  parts : Parts n
  separates : ∀ x : H n, (∀ p : Probe n, ⟪p.value,x⟫ = 0) → x=0
  elliptic : ∀ (x : H n) (l : ℝ), Weak x l →
    ∃ f : ℍ → ℂ, (x : ℍ → ℂ) =ᵐ[area43 n] f ∧ Autom33 n false 0 f ∧ Continuous f ∧ Eigen37 l f
  liouville : ∀ (f : ℍ → ℂ) (l : ℝ), Autom33 n false 0 f → MemLp f 2 (area43 n) →
    Continuous f → Eigen37 l f → l ≤ 0 → ∃ c : ℂ, ∀ z, f z = c

theorem dense (d : Local n) : DenseRange (J n) := by
  let R := (J n).toLinearMap.range.topologicalClosure
  let : CompleteSpace R := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  have a : Rᗮ = ⊥ := by
    apply eq_bot_iff.mpr
    intro x h
    change x = 0
    refine d.separates x fun p => h _ ?_
    exact Submodule.le_topologicalClosure _ ⟨test p,rfl⟩
  have v : R = ⊤ := R.orthogonal_eq_bot_iff.mp a
  intro x
  change x ∈ R
  rw [v]
  exact Submodule.mem_top

theorem unique_ae (sf : Squarefree n) {f g : ℍ → ℂ} (a : Autom33 n false 0 f)
    (b : Autom33 n false 0 g) (c : Continuous f) (e : Continuous g)
    (p : f =ᵐ[area43 n] g) : f = g := by
  let _ := count33
  let _ := open36
  have t := (ae_restrict_iff' (actual33 sf).meas).mp p
  have u : ∀ᵐ z : ℍ, ∀ r : G33, r • z ∈ region33 n → f (r • z) = g (r • z) :=
    ae_all_iff.mpr fun r => (mp33 r).quasiMeasurePreserving.ae t
  apply MeasureTheory.Measure.eq_of_ae_eq (μ:=volume) _ c e
  filter_upwards [u,(actual33 sf).cover] with z hv hz
  obtain ⟨r,hr,hz⟩ := hz
  exact ((stable36 a r hr z).symm.trans (hv r hz)).trans (stable36 b r hr z)

theorem dual (d : Local n) (u : W n) (l : ℝ) (a : weak43 (J n) u l) :
    Weak (J n u) l := by
  intro p
  have e := a (test p)
  rw [parts d.parts,test_value,Probe.rhs,inner_add_left,Complex.ofReal_add,Complex.ofReal_one,
    add_mul,one_mul] at e
  exact add_left_cancel e

theorem energy_zero (d : Local n) (u : W n) (h : ‖u‖^2 ≤ ‖J n u‖^2) :
    Weak (J n u) 0 := by
  have b : u.val 1 = 0 := norm_eq_zero.mp (by nlinarith [energy u,sq_nonneg ‖u.val 2‖])
  have c : u.val 2 = 0 := norm_eq_zero.mp (by nlinarith [energy u,sq_nonneg ‖u.val 1‖])
  apply dual d
  intro w
  change ⟪w.val,u.val⟫ = ((1+0:ℝ):ℂ)*⟪w.val 0,u.val 0⟫
  simp [PiLp.inner_apply,Fin.sum_univ_three,b,c]

theorem positive {l : ℝ} {f : ℂ → ℝ} (a : PDE37 l f) : PositiveDerivatives43 l f := by
  intro z hz
  obtain ⟨b,c⟩ := a z hz
  exact ⟨b,by unfold laplace37 at c;linarith⟩

def ambient (sf : Squarefree n) (d : Local n) : Ambient43 sf where
  W := W n
  J := J n
  dense := dense d
  degenerate u h f a b c := by
    obtain ⟨g,e,z,v,j⟩ := d.elliptic _ _ (energy_zero d u h)
    rw [unique_ae sf a z b v (c.symm.trans e)]
    exact d.liouville g 0 z ((Lp.memLp _).ae_eq e) v j le_rfl
  elliptic u l a := by
    obtain ⟨f,e,z,v,r,i⟩ := d.elliptic _ _ (dual d u l a)
    exact ⟨f,e,z,v,positive r,positive i⟩

theorem no_negative (d : Local n) (x : H n) (b : Weak x (-1)) : x = 0 := by
  obtain ⟨f,e,z,v,r,i⟩ := d.elliptic _ _ b
  obtain ⟨c,h⟩ := d.liouville f (-1) z ((Lp.memLp _).ae_eq e) v ⟨r,i⟩ (by norm_num)
  have zero (P : ℂ → ℝ) (a : PDE37 (-1) (coord37 f P)) (w : ℍ) : P (f w) = 0 := by
    have j := (a w w.im_pos).2
    have ne : coord37 f P =ᶠ[𝓝 (w:ℂ)] fun _ => P c := by
      filter_upwards [(isOpen_lt continuous_const Complex.continuous_im).mem_nhds w.im_pos] with y hy
      rw [coord37,dif_pos hy,h]
    have der (t : ℂ) : partial37 t (partial37 t (coord37 f P)) w = 0 := by
      have g : partial37 t (coord37 f P) =ᶠ[𝓝 (w:ℂ)] fun _ => 0 := by
        filter_upwards [eventually_eventually_nhds.mpr ne] with y hy
        rw [partial37,Filter.EventuallyEq.fderiv_eq hy]
        simp
      rw [partial37,Filter.EventuallyEq.fderiv_eq g]
      simp
    rw [laplace37,der,der,coord37,dif_pos (show 0 < (w:ℂ).im from w.im_pos)] at j
    simpa using j.symm
  have h0 : f = 0 := funext fun w => Complex.ext (zero _ r w) (zero _ i w)
  apply Lp.ext
  rw [h0] at e
  exact e.trans (Lp.coeFn_zero _ _ _).symm

open ContinuousLinearMap
theorem resolve (d : Local n) (x y : H n)
    (h : ∀ p : Probe n, ⟪p.rhs,y⟫ = ⟪p.value,x⟫) : y = resolvent43 (J n) x := by
  apply sub_eq_zero.mp
  apply no_negative d
  intro p
  have e := parts d.parts p (adjoint (J n) x)
  rw [adjoint_inner_right,test_value,←h] at e
  have b : ⟪p.rhs,y-resolvent43 (J n) x⟫ = 0 := by
    rw [inner_sub_right,sub_eq_zero]
    exact e
  rw [Probe.rhs,inner_add_left] at b
  rw [Complex.ofReal_neg,Complex.ofReal_one,neg_one_mul]
  exact eq_neg_of_add_eq_zero_right b
end MX91
