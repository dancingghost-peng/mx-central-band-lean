import Gap93
import MeanMap93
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

variable {C : ℝ} {f g : ℍ → ℂ} {u v : Triple n}
structure Witness (u : Triple n) (f : ℍ → ℂ) : Prop where
  a : BC n f
  j : Jet f
  val : (u 0 : ℍ → ℂ) =ᵐ[area43 n] f
  dx : (u 1 : ℍ → ℂ) =ᵐ[area43 n] grad 1 f
  dy : (u 2 : ℍ → ℂ) =ᵐ[area43 n] grad Complex.I f

theorem witness (p : Probe n) : Witness p.graph p.f :=
  ⟨bounded_probe p,jet_probe p,p.val2.coeFn_toLp,p.dx2.coeFn_toLp,p.dy2.coeFn_toLp⟩

theorem w_zero : Witness (0 : Triple n) 0 := by
  refine ⟨BC.zero,jet_zero,Lp.coeFn_zero _ _ _,?_,?_⟩ <;>
    rw [grd0] <;> exact Lp.coeFn_zero _ _ _
theorem Witness.plus (a : Witness u f) (b : Witness v g) : Witness (u+v) (f+g) := by
  refine ⟨a.a.plus b.a,a.j.add b.j,?_,?_,?_⟩
  · exact (Lp.coeFn_add (u 0) (v 0)).trans (a.val.add b.val)
  · rw [a.j.ga b.j];exact (Lp.coeFn_add (u 1) (v 1)).trans (a.dx.add b.dx)
  rw [a.j.ga b.j];exact (Lp.coeFn_add (u 2) (v 2)).trans (a.dy.add b.dy)

theorem scale_ae (c : ℂ) {x : H n} (e : (x : ℍ → ℂ) =ᵐ[area43 n] f) :
    ((c • x : H n) : ℍ → ℂ) =ᵐ[area43 n] (c • f) := by
  refine (Lp.coeFn_smul c x).trans ?_
  filter_upwards [e] with z h
  simp only [Pi.smul_apply,h]
theorem Witness.scale (a : Witness u f) (c : ℂ) : Witness (c • u) (c • f) := by
  refine ⟨a.a.scale c,a.j.mul c,scale_ae c a.val,?_,?_⟩
  · rw [a.j.gm];exact scale_ae c a.dx
  rw [a.j.gm];exact scale_ae c a.dy

theorem loss_pay (sf : Squarefree n) (p : 0≤C) (b : Budget n C) (w : Witness u f) :
    MemLp (loss n f) 2 (area43 n) ∧
    (∫ z, ‖loss n f z‖^2 ∂area43 n) ≤ (1+n*C)*‖u‖^2 := by
  have r := sqmem _ w.dx
  have s := sqmem _ w.dy
  have e : Integrable (E f) (area43 n) := r.add s
  obtain ⟨k,q⟩ := b _ (w.j.invariant w.a.aut) w.j.ec (Epos _) e
  have d := sqmem _ w.val
  have i := d.add (k.const_mul (n:ℝ))
  have m : Measurable (loss n f) := (Complex.measurable_ofReal.comp ht_meas).mul
    (w.a.cont.measurable.sub (avg_meas n w.a.cont))
  have l : Integrable (fun z => ‖loss n f z‖^2) (area43 n) := by
    apply i.mono' (m.norm.pow_const 2).aestronglyMeasurable
    filter_upwards with z
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact loss_bound sf w.j w.a.cont z
  refine ⟨(memLp_two_iff_integrable_sq_norm m.aestronglyMeasurable).mpr l,?_⟩
  apply (integral_mono l i (loss_bound sf w.j w.a.cont)).trans
  simp only [Pi.add_apply,integral_add d (k.const_mul _),integral_const_mul]
  unfold E at q
  rw [integral_add r s,error43 w.dx,error43 w.dy] at q
  rw [error43 w.val,PiLp.norm_sq_eq_of_L2,Fin.sum_univ_three]
  unfold E
  nlinarith [mul_le_mul_of_nonneg_left q (Nat.cast_nonneg n : 0 ≤ (n:ℝ)),
    mul_nonneg (mul_nonneg (Nat.cast_nonneg n : 0≤(n:ℝ)) p) (sq_nonneg ‖u 0‖),
    sq_nonneg ‖u 1‖,sq_nonneg ‖u 2‖]
end MX93
