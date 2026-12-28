import Recover92
import Cover92
import Parts92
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

theorem coordinate {l : ℝ} {f : ℂ → ℝ} (h : PDE37 l f) {F : ℍ → ℂ} {P : ℂ → ℝ}
    (e : ∀ z : ℍ, P (F z) = f z) : PDE37 l (coord37 F P) := by
  intro x hx
  have u : coord37 F P =ᶠ[𝓝 x] f := by
    filter_upwards [hnhds hx] with y hy
    rw [coord37,dif_pos (show 0<y.im from hy)]
    exact e ⟨y,hy⟩
  exact ⟨(h _ hx).1.congr_of_eventuallyEq u,by rw [eqlp u,u.eq_of_nhds,(h _ hx).2]⟩

theorem elliptic (sf : Squarefree n) (x : H n) (l : ℝ) (h : Weak x l) :
    ∃ f : ℍ → ℂ, (x : ℍ → ℂ) =ᵐ[area43 n] f ∧ Autom33 n false 0 f ∧ Continuous f ∧ Eigen37 l f := by
  obtain ⟨a,v,c⟩ := component sf (re n) x
  obtain ⟨b,w,d⟩ := component sf (im n) x
  obtain ⟨f,i,cf,s,u⟩ := recover v (descend sf (re n) x c v h)
  obtain ⟨g,j,cg,t,r⟩ := recover w (descend sf (im n) x d w h)
  let F : ℍ → ℂ := fun z => ⟨f z,g z⟩
  refine ⟨F,?_,?_,?_,coordinate i (fun _ => rfl),coordinate j (fun _ => rfl)⟩
  · filter_upwards [c,d,ae_restrict_of_ae u,ae_restrict_of_ae r] with z A B A' B'
    exact Complex.ext (A.trans A') (B.trans B')
  · intro y hy z
    let m : eff33 n := ⟨_,Subgroup.mem_map.mpr ⟨y,hy,rfl⟩⟩
    simp [phase33]
    exact Complex.ext (s m z) (t m z)
  · exact Complex.equivRealProdCLM.symm.continuous.comp (cf.cont.prodMk cg.cont)

theorem tests (sf : Squarefree n) : MX91.Tests n :=
  ⟨parts sf,separates sf,elliptic sf⟩
end MX92
