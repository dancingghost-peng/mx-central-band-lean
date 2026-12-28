import Complete30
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

/-- Agreement of the derivative branch with the punctured quotient, with
    no restriction to a chosen direction of approach. -/
theorem origin30 {y : ℝ} (hy : 0 < y) :
    Tendsto (fun v : ℂ => π*Complex.I / Complex.sinh (π*v) *
      (JJ (2*Complex.I*v) y - JJ (-2*Complex.I*v) y))
      (𝓝[≠] 0) (𝓝 (waveKernel 1 0 y)) := by
  have h : HasDerivAt (fun w => JJ w y) (dj 0 y) 0 :=
    (j_order (v:=0) (by norm_num) hy).hasDerivAt
  have d (c : ℂ) : HasDerivAt (fun v => JJ (c*v) y) (dj 0 y*c) 0 := by
    have hx : HasDerivAt (fun w => JJ w y) (dj 0 y) (c*0) := by rwa [mul_zero]
    simpa only [mul_one] using! hx.comp (0:ℂ) ((hasDerivAt_id' (0:ℂ)).const_mul c)
  have num := ((d (2*Complex.I)).sub (d (-2*Complex.I))).tendsto_slope_zero
  have den := (((hasDerivAt_id' (0:ℂ)).const_mul (π:ℂ)).csinh).tendsto_slope_zero
  simp only [Pi.sub_apply,zero_add,mul_zero,sub_self,sub_zero,Complex.cosh_zero,Complex.sinh_zero,
    mul_one,one_mul,smul_eq_mul] at num den
  have hπ := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  have a := (num.div den hπ).const_mul ((π:ℂ)*Complex.I)
  have eq : (π:ℂ)*Complex.I*((dj 0 y*(2*Complex.I)-dj 0 y*(-2*Complex.I))/π)
      = waveKernel 1 0 y := by
    rw [zero_mode]
    change _ = -4 * dj 0 y
    field_simp
    ring_nf
    simp only [Complex.I_sq];ring
  rw [eq] at a
  apply a.congr'
  filter_upwards [self_mem_nhdsWithin] with v hv
  have hn : v ≠ 0 := hv
  rw [Pi.div_apply,mul_div_mul_left _ _ (inv_ne_zero hn)]
  ring

theorem density_abs30 {a : ℝ} {σ ev : ℂ} {f : ℝ → ℂ} {m : ℂ → ℂ}
    (b : ClassicalKernel a σ ev f m) {s : ℂ} (hs : s.re = a) :
    IntegrableOn (densityM f s) (Set.Ioi 0) := by
  have e : densityM f s = fun y => densityM f a y * pl y (s-a) := by
    funext y
    change f y * pl y s / (y:ℂ) = f y * pl y a / (y:ℂ) * pl y (s-a)
    rw [div_mul_eq_mul_div,mul_assoc,pl_mul,add_sub_cancel]
  rw [e]
  apply b.absolute.mul_bdd (by unfold pl;fun_prop) (c:=1)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  rw [pl_norm hy,Complex.sub_re,Complex.ofReal_re,hs,sub_self,Real.rpow_zero]

theorem k_integrand30 (v : ℂ) {y : ℝ} (hy : 0 < y) :
    IntegrableOn (fun u : ℝ => (Real.exp (-(4*π*y)*Real.cosh u):ℂ)*Complex.cosh (v*u))
      (Set.Ioi 0) := by
  have hi := (sch_sub (ray_pos hy) v).1
  have a := ((hi.comp_neg.integrableOn (s:=Set.Ioi 0)).add hi.integrableOn).const_mul
    ((2 * pl (ray y) v)⁻¹)
  apply a.congr
  filter_upwards with u
  simp only [Pi.add_apply,shv_eq (ray_pos hy),Real.cosh_neg,Complex.ofReal_neg,
    mul_neg,Complex.cosh,show -(2*ray y) = -(4*π*y) by unfold ray;ring]
  have hn := pl_ne (ray y) v
  field_simp
  ring

theorem bk313_maass {s v : ℂ} (hl : 7/32 < s.re) (hu : s.re < 1/2)
    {sg : ℤ} (h : sg=1 ∨ sg= -1) (hv : |v.im| ≤ 7/64) :
    IntegrableOn (densityM (waveKernel sg v) s) (Set.Ioi 0) ∧
      momentM (waveKernel sg v) s = maassSymbol sg v s := by
  let b := bk313_30.maass _ hl hu sg h v hv
  exact ⟨density_abs30 b rfl,b.bk313 s rfl⟩

theorem bk313_hol {s : ℂ} (hl : 7/32 < s.re) (hu : s.re < 1/2)
    {k : ℕ} (hk : 2 ≤ k) (he : Even k) :
    IntegrableOn (densityM (holKernel k) s) (Set.Ioi 0) ∧
      momentM (holKernel k) s = holSymbol k s := by
  let b := bk313_30.hol _ hl hu k hk he
  exact ⟨density_abs30 b rfl,b.bk313 s rfl⟩

end Spec

end Estimate
end MX19
