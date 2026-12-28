import Limit90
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


def fwd (g : ℂ → ℂ) (t : Tag) := g (order t.2.1)
def back (H : ℝ → ℂ) (sg : ℤ) (h : Bool) (t : Tag) : ℂ :=
  if h = false ∨ sg=1 then
    mell42 H (if h then holKernel t.1 else waveKernel sg (order t.2.1)) *
    (if sg=1 then 1 else if t.2.2 then -1 else 1) else 0

theorem dir (a : Ready42 s) (b : Ready42 r) (sf : Squarefree N)
    (g : ∀ f, Spectral42 f → Bound r N false (fwd f))
    (t : BK314_42 (fixedCols42 r N false) (fixedLine42 N)) :
    BK314_42 (fixedCols42 s N false) (fixedLine42 N) := by
  intro f hf x y hx hy
  obtain ⟨z,hz,e⟩ := t f hf x y hx hy
  refine ⟨z,hz,?_⟩
  have w (p : Seeds32) (i : ℕ) :
      (if (Tab p N false).live i then f (order ((Tab p N false).ν i)) *
        discrete42 (fixedCols42 p N false) 1 x y i else 0) =
      term p N false (fwd f) x y i := by
    change (if p.live32 N false i then _ else _) = _
    simp only [term,entry,key,fwd,discrete42,twistSign42,Bool.false_eq_true,if_false,
      if_true,one_mul,row,mul_assoc]
  simp_rw [w r] at e
  simp_rw [w s]
  rw [move_sum a b sf (g f hf) hx hy]
  exact e

def allTerms (s : Seeds32) (N : ℕ) (sg : ℤ) (H : ℝ → ℂ) (x y : ℕ) (u : Bool × ℕ) :=
  term s N u.1 (back H sg u.1) x y u.2

theorem back_eq (p : Seeds32) (N : ℕ) (sg : ℤ) (H : ℝ → ℂ) (x y : ℕ)
    (z : Roster42 p N sg) :
    mell42 H (kernel42 (Tab p N z.val.1) sg z.val.2) *
      discrete42 (fixedCols42 p N z.val.1) sg x y z.val.2 =
    allTerms p N sg H x y z.val := by
  rcases z with ⟨⟨h,i⟩,hi,hg⟩
  change h = false ∨ sg=1 at hg
  change p.live32 N h i at hi
  change mell42 H (kernel42 (Tab p N h) sg i) * discrete42 (fixedCols42 p N h) sg x y i =
    term p N h (back H sg h) x y i
  rw [term,if_pos hi,entry,back,if_pos hg,kernel42,discrete42,twistSign42]
  cases h
  · simp only [key,Bool.false_eq_true,if_false,row,mul_assoc]
  · have e : sg=1 := hg.resolve_left (by decide)
    simp only [key,e,if_true,row,mul_assoc]

theorem joined (p : Seeds32) (N : ℕ) (sg : ℤ) (H : ℝ → ℂ) (hx : 0<x) (hy : 0<y)
    (d : ∀ h, Bound p N h (back H sg h)) :
    (∑' z : Roster42 p N sg, mell42 H (kernel42 (Tab p N z.val.1) sg z.val.2) *
      discrete42 (fixedCols42 p N z.val.1) sg x y z.val.2) =
    ∑' h, ∑' i, term p N h (back H sg h) x y i := by
  have sc : Summable (allTerms p N sg H x y) := by
    apply Summable.of_norm
    apply (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr
    exact ⟨fun h => (abs_sum (d h) hx hy).norm,(hasSum_fintype _).summable⟩
  have sub : Function.support (allTerms p N sg H x y) ⊆
      {u : Bool × ℕ | p.live32 N u.1 u.2 ∧ (u.1=false ∨ sg=1)} := by
    intro u hu
    change allTerms p N sg H x y u ≠ 0 at hu
    by_contra ne
    change ¬(p.live32 N u.1 u.2 ∧ (u.1=false ∨ sg=1)) at ne
    by_cases v : p.live32 N u.1 u.2
    · have k := fun w => ne ⟨v,w⟩
      exact hu (by simp only [allTerms,term,if_pos v,entry,back,if_neg k,zero_mul])
    simp [allTerms,term,v] at hu
  simp_rw [back_eq]
  exact (tsum_subtype_eq_of_support_subset sub).trans sc.tsum_prod

theorem inv (a : Ready42 s) (b : Ready42 r) (sf : Squarefree N)
    (g : ∀ H, Geometric42 H → ∀ h, Bound r N h (back H sg h))
    (t : BK319_42 r N sg (fixedCols42 r N) (fixedLine42 N)) :
    BK319_42 s N sg (fixedCols42 s N) (fixedLine42 N) := by
  intro H hf x y hx hy
  obtain ⟨z,hz,e⟩ := t H hf x y hx hy
  refine ⟨z,hz,?_⟩
  rw [joined r N sg H hx hy (g H hf)] at e
  rw [joined s N sg H hx hy (fun h => (g H hf h).move a b sf)]
  exact Eq.trans (congrArg (fun w : ℂ => w + _) (tsum_congr (fun h =>
    move_sum a b sf (g H hf h) hx hy))) e

/-- One witness per literature application. The sieve constant is fixed before
the level, parity, height, and column. No equality of the witnesses is required. -/
structure Sources : Prop where
  dr : ∀ α : ℝ, 0 < α → ∃ C : ℝ, ∀ N, Squarefree N → ∀ h,
    ∃ r : Seeds32, Ready42 r ∧ ∃ b : Columns42 (Tab r N h), Dr42 b C α
  bk : ∀ N, Squarefree N → ∃ r : Seeds32, Ready42 r ∧
    (∀ f, Spectral42 f → Bound r N false (fwd f)) ∧
    ∃ b : Columns42 (Tab r N false), ∃ A : Lines42 N, BK314_42 b A
  rev : ∀ N, Squarefree N → ∀ sg, sg=1 ∨ sg= -1 →
    ∃ r : Seeds32, Ready42 r ∧ (∀ H, Geometric42 H → ∀ h, Bound r N h (back H sg h)) ∧
    ∃ b : ∀ h, Columns42 (Tab r N h), ∃ A : Lines42 N, BK319_42 r N sg b A
  weil : Weil42
  zeta : LogZeta42

theorem reference (t : Sources) : References42 where
  drappeau α hα := by
    obtain ⟨C,c⟩ := t.dr α hα
    refine ⟨C,fun s a N sf h => ?_⟩
    obtain ⟨r,b,v,d⟩ := c N sf h
    exact ⟨_,sieve_transport a b sf (d.move (fixedCols42 r N h))⟩
  forward s a N sf := by
    obtain ⟨r,b,g,v,W,f⟩ := t.bk N sf
    exact ⟨_,_,dir a b sf g (f.move sf _ _)⟩
  backward s a N sf sg hsg := by
    obtain ⟨r,b,g,v,W,f⟩ := t.rev N sf sg hsg
    exact ⟨_,_,inv a b sf g (f.move sf _ _)⟩
  weil := t.weil
  zeta := t.zeta
end MX90
