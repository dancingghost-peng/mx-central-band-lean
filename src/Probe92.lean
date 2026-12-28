import Reg92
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

variable {f : ℂ → ℝ}

def complex (f : ℂ → ℝ) (z : ℍ) : ℂ := f z

theorem coord_re (f : ℂ → ℝ) {x : ℂ} (h : H37 x) :
    coord37 (complex f) Complex.re =ᶠ[𝓝 x] f := by
  filter_upwards [hnhds h] with w hw
  rw [coord37,dif_pos (show 0<w.im from hw)]
  rfl

theorem coord_im (f : ℂ → ℝ) : coord37 (complex f) Complex.im = (fun _ => 0) := by
  funext x
  unfold coord37
  split <;> rfl

theorem lap_c (f : ℂ → ℝ) : lap (complex f) = complex (laplace37 f) := by
  have i (v : ℂ) : partial37 v (fun _ => 0) = fun _ => 0 := by funext;simp [partial37]
  funext z
  apply Complex.ext
  · exact eqlp (coord_re _ z.im_pos)
  change laplace37 (coord37 (complex f) Complex.im) z = 0
  rw [coord_im,laplace37,i,i,i,i]
  ring

theorem grad_c (f : ℂ → ℝ) (v : ℂ) :
    grad v (complex f) = (fun z : ℍ => ((z.im*partial37 v f z : ℝ):ℂ)) := by
  funext z
  have i : partial37 v (fun _ => 0) = fun _ => 0 := by funext;simp [partial37]
  rw [grad,coord_im,i,(eqpd (coord_re f z.im_pos) v).eq_of_nhds,Complex.ofReal_mul]
  rfl

theorem Reg.cc (a : Reg n f) : Continuous (complex f) :=
  Complex.continuous_ofReal.comp a.sm.cont

theorem Reg.auto (a : Reg n f) : Autom33 n false 0 (complex f) := by
  intro g hg z
  let t : eff33 n := ⟨_,Subgroup.mem_map.mpr ⟨g,hg,rfl⟩⟩
  have j : f (g • z : ℍ) = f z := a.orb t z
  simp [complex,phase33]
  exact j

theorem Reg.mem (sf : Squarefree n) (a : Reg n f) : MemLp (complex f) 2 (area43 n) := by
  let := finite sf
  obtain ⟨C,h⟩ := a.bdd
  exact MemLp.of_bound a.cc.aestronglyMeasurable C (Eventually.of_forall fun z => by
    rw [complex,Complex.norm_real,Real.norm_eq_abs];exact h z)

theorem Reg.mem_grad (sf : Squarefree n) (a : Reg n f) {v : ℂ} (h : v=1 ∨ v=Complex.I) :
    MemLp (grad v (complex f)) 2 (area43 n) := by
  let := finite sf
  obtain ⟨C,b⟩ := a.dgrad
  rw [grad_c]
  have m : Continuous (fun z : ℍ => ((z.im*partial37 v f z : ℝ):ℂ)) :=
    Complex.continuous_ofReal.comp (UpperHalfPlane.continuous_im.mul (a.sm.pd v).cont)
  apply MemLp.of_bound m.aestronglyMeasurable C
  filter_upwards with z
  rw [Complex.norm_real,Real.norm_eq_abs]
  rcases h with rfl|rfl
  · exact (b z).1
  exact (b z).2

def probe (sf : Squarefree n) (a : Reg n f) : Probe n where
  f := complex f
  auto := a.auto
  cont := a.cc
  smooth z h := ⟨(a.sm z h).congr_of_eventuallyEq (coord_re f h),by
    rw [coord_im]; exact contDiffAt_const⟩
  supp := by
    obtain ⟨K,h,u⟩ := a.supp
    refine ⟨K,h,fun z hz => ?_⟩
    obtain ⟨g,j⟩ := u z (by simpa [complex] using hz)
    obtain ⟨b,m,t⟩ := repr33 g
    exact ⟨b,m,by rw [←t];exact j⟩
  lauto := by rw [lap_c]; exact a.lp.auto
  lcont := by rw [lap_c];exact a.lp.cc
  bound := by
    obtain ⟨C,b⟩ := a.bdd
    obtain ⟨T,y⟩ := a.lp.bdd
    rw [lap_c]
    refine ⟨C+T,fun z => ?_⟩
    simpa [complex] using add_le_add (b z) (y z)
  val2 := a.mem sf
  dx2 := a.mem_grad sf (Or.inl rfl)
  dy2 := a.mem_grad sf (Or.inr rfl)
  lap2 := by rw [lap_c];exact a.lp.mem sf
end MX92
