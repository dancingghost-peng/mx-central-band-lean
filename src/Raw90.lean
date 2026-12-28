import Trace90
open MeasureTheory Filter Real
open scoped Topology UpperHalfPlane ENNReal ContDiff Classical
noncomputable section
namespace MX90
open Finset MX MX18 MX19 MX19.Estimate MX19.Estimate.Spec
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 10000
attribute [local irreducible] code32 origin32 key32
variable {N i j x y k : ℕ} {h : Bool} {s r : Seeds32} {U : ℝ} {sg : ℤ}

def forwardTerms (s : Seeds32) (N : ℕ) (f : ℂ → ℂ) (x y i : ℕ) :=
  if s.live32 N false i then f (order ((Tab s N false).ν i)) *
    discrete42 (fixedCols42 s N false) 1 x y i else 0

def reverseTerms (s : Seeds32) (N : ℕ) (sg : ℤ) (H : ℝ → ℂ) (x y : ℕ)
    (v : Roster42 s N sg) :=
  mell42 H (kernel42 (Tab s N v.val.1) sg v.val.2) *
    discrete42 (fixedCols42 s N v.val.1) sg x y v.val.2

/-- Identities with actual unconditionally convergent series, not assigned tsum values.
Each identity need hold on only one certified basis. -/
def Forward (s : Seeds32) (N : ℕ) :=
  ∀ f, Spectral42 f → ∀ x y, 0<x → 0<y → ∃ g d : ℂ,
    GeomSum42 N 1 (positiveJ42 f) x y g ∧ HasSum (forwardTerms s N f x y) d ∧
    d + cont42 (fixedLine42 N) f x y = (if x=y then ∫ u, mu31 f u else 0) + g

def Reverse (s : Seeds32) (N : ℕ) (sg : ℤ) :=
  ∀ H, Geometric42 H → ∀ x y, 0<x → 0<y → ∃ g d : ℂ,
    GeomSum42 N sg H x y g ∧ HasSum (reverseTerms s N sg H x y) d ∧
    d + cont42 (fixedLine42 N) (fun u => mell42 H (waveKernel sg u)) x y = g

theorem Forward.budget (f : Forward s N) (g : ℂ → ℂ) (v : Spectral42 g) :
    Bound s N false (fwd g) := by
  intro x hx
  obtain ⟨_,_,_,a,_⟩ := f g v x x hx hx
  refine ⟨∑' i, ‖forwardTerms s N g x x i‖,fun U _ => ?_⟩
  refine le_trans (le_of_eq ?_) (a.summable.norm.sum_le_tsum (rows s N false U) (fun i _ => norm_nonneg _))
  refine sum_congr rfl fun i hi => ?_
  simp only [diagonal,forwardTerms,if_pos (live hi),discrete42,twistSign42,key,fwd,
    Bool.false_eq_true,if_false,if_true,one_mul,row,norm_mul,norm_star,sq]

theorem Reverse.budget (f : Reverse s N sg) (H : ℝ → ℂ) (v : Geometric42 H) (h : Bool) :
    Bound s N h (back H sg h) := by
  intro x hx
  obtain ⟨_,_,_,a,_⟩ := f H v x x hx hx
  by_cases e : h=false ∨ sg=1
  · refine ⟨∑' i, ‖reverseTerms s N sg H x x i‖,fun U _ => ?_⟩
    let I := rows s N h U
    let j (i : I) : Roster42 s N sg := ⟨(h,i.val),live i.property,e⟩
    have inj : Function.Injective j := fun p q z =>
      Subtype.ext (congrArg (fun t : Roster42 s N sg => t.val.2) z)
    apply le_trans _ (a.summable.norm.sum_le_tsum (I.attach.image j) (fun i _ => norm_nonneg _))
    rw [sum_image inj.injOn]
    change ∑ i ∈ I, _ ≤ _
    rw [←sum_attach I (diagonal s N h (back H sg h) x)]
    apply le_of_eq
    refine sum_congr rfl fun i hi => ?_
    rw [reverseTerms,back_eq]
    change _ = ‖term s N h (back H sg h) x x i.val‖
    rw [term,if_pos (live i.property),diagonal,entry,norm_mul,norm_mul,norm_star,sq,mul_assoc]
  exact ⟨0,fun U _ => by simp only [diagonal,back,if_neg e,norm_zero,zero_mul,sum_const_zero,le_refl]⟩

structure Articles : Prop where
  dr : ∀ α : ℝ, 0 < α → ∃ C : ℝ, ∀ N, Squarefree N → ∀ h,
    ∃ r : Seeds32, Ready42 r ∧ ∃ b : Columns42 (Tab r N h), Dr42 b C α
  bk : ∀ N, Squarefree N → ∃ r : Seeds32, Ready42 r ∧ Forward r N
  rev : ∀ N, Squarefree N → ∀ sg, sg=1 ∨ sg= -1 →
    ∃ r : Seeds32, Ready42 r ∧ Reverse r N sg
  weil : Weil42
  zeta : LogZeta42

theorem Articles.read (v : Articles) : Sources where
  dr := v.dr
  bk N sf := by
    obtain ⟨r,a,f⟩ := v.bk N sf
    refine ⟨r,a,f.budget,fixedCols42 r N false,fixedLine42 N,fun g w x y hx hy => ?_⟩
    obtain ⟨z,d,t,m,e⟩ := f g w x y hx hy
    exact ⟨z,t,(congrArg (fun u : ℂ => u + _) m.tsum_eq).trans e⟩
  rev N sf sg hs := by
    obtain ⟨r,a,f⟩ := v.rev N sf sg hs
    refine ⟨r,a,f.budget,fixedCols42 r N,fixedLine42 N,fun g w x y hx hy => ?_⟩
    obtain ⟨z,d,t,m,e⟩ := f g w x y hx hy
    exact ⟨z,t,(congrArg (fun u : ℂ => u + _) m.tsum_eq).trans e⟩
  weil := v.weil
  zeta := v.zeta
end MX90
