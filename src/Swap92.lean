import Probe92
open MeasureTheory Filter Set Real
open scoped Topology UpperHalfPlane ENNReal ContDiff MatrixGroups ComplexInnerProductSpace Classical
noncomputable section
namespace MX92
open MX91
open MX MX18 MX19 MX19.Estimate MX19.Estimate.Spec CongruenceSubgroup
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
variable {n : ℕ} {sf : Squarefree n}

variable {f g : ℂ → ℝ}

theorem ib (sf : Squarefree n) (h : Reg n f) :
    Integrable (complex f) (area43 n) := by
  let := finite sf
  exact (h.mem sf).integrable (by norm_num)

theorem bound (p : Probe n) : ∃ C : ℝ, ∀ z, ‖p.shifted z‖ ≤ C := by
  obtain ⟨M,h⟩ := p.bound
  exact ⟨M,fun z => (norm_add_le _ _).trans (h z)⟩

theorem trace_zero (sf : Squarefree n) (a : Reg n f) :
    (∫ z in region33 n, complex (laplace37 f) z) = 0 := by
  let p := probe sf a
  have u : Autom33 n false 0 (fun _ => 1) := by intro g hg z; simp [phase33]
  have v := MX91.symm (f:=p.shifted) (g:=fun _ => 1) sf plane (p.cont.add p.lcont) continuous_const p.stable u
    (bound p) ⟨1,fun _ => by simp⟩
  have j (z : ℍ) : conv profile (fun _ => 1) z = 1 := by
    simpa [conv,kernel,integral_complex_ofReal] using congrArg Complex.ofReal (mass plane z)
  simp_rw [probe_eq plane,j,star_one,mul_one] at v
  change (∫ z in region33 n, complex f z + lap (complex f) z) = ∫ z in region33 n, complex f z at v
  rw [lap_c,integral_add (ib sf a) (ib sf a.lp)] at v
  exact add_left_cancel (v.trans (add_zero _).symm)

theorem swap (sf : Squarefree n) (p q : Probe n) :
    ⟪p.rhs,q.value⟫ = ⟪p.value,q.rhs⟫ := by
  have v := MX91.symm (f:=q.shifted) (g:=p.shifted) sf plane (q.cont.add q.lcont) (p.cont.add p.lcont)
    q.stable p.stable (bound q) (bound p)
  simp_rw [probe_eq plane] at v
  rw [L2.inner_def,L2.inner_def]
  refine Eq.trans ?_ (v.symm.trans ?_)
  · apply integral_congr_ae
    filter_upwards [p.rhs_ae, q.val2.coeFn_toLp] with z hz hy
    unfold Probe.value
    rw [hz,hy];rfl
  · apply integral_congr_ae
    filter_upwards [q.rhs_ae, p.val2.coeFn_toLp] with z hz hy
    unfold Probe.value
    rw [hz,hy];rfl

theorem reg_comp (p : Probe n) (P : ℂ → ℝ) (d : P 0 = 0)
    (h : Sm (coord37 p.f P)) : Reg n (coord37 p.f P) := by
  refine ⟨h,fun g z => by rw [coord37val,coord37val,(stable36 p.auto).eff],?_⟩
  obtain ⟨K,j,b⟩ := p.supp
  refine ⟨K,j,fun z t => ?_⟩
  change onH37 (coord37 p.f P) z ≠ 0 at t
  rw [coord37val] at t
  obtain ⟨g,hg,w⟩ := b z (fun e => t (by rw [e,d]))
  exact ⟨⟨_,Subgroup.mem_map.mpr ⟨g,hg,rfl⟩⟩,w⟩

theorem rr (p : Probe n) : Reg n (coord37 p.f Complex.re) :=
  reg_comp p _ rfl fun _ h => (p.smooth _ h).1
theorem ii (p : Probe n) : Reg n (coord37 p.f Complex.im) :=
  reg_comp p _ rfl fun _ h => (p.smooth _ h).2
end MX92
