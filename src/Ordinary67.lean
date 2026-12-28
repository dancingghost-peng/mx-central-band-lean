import Series67
import Plain66
import Classics42
open Finset Filter
noncomputable section
namespace MX67
open MX MX19 MX58 MX19.Estimate MX19.Estimate.Spec
open scoped FourierTransform Classical
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 15000
variable {p c z t B W m n : ℕ} {a b sg : ℤ}

open MX18 MX49 MX59 Real

/-- Same choices for every test, frequency and dilation on each level. -/
structure Ordinary (s : Seeds32) (sg : ℤ) where
  cols : ∀ L, Squarefree L → ∀ h, Columns42 (s.basis32 L h)
  lines : ∀ L, Squarefree L → Lines42 L
  back : ∀ L (sf : Squarefree L), BK319_42 s L sg (cols L sf) (lines L sf)

variable {s : Seeds32}

def ofRef (R : References42) (r : Ready42 s) (hs : sg=1 ∨ sg= -1) : Ordinary s sg where
  cols L sf := (R.backward s r L sf sg hs).choose
  lines L sf := (R.backward s r L sf sg hs).choose_spec.choose
  back L sf := (R.backward s r L sf sg hs).choose_spec.choose_spec

def Ordinary.spec (a : Ordinary s sg) (H : ℝ → ℂ) : Table :=
  fun L x y => if sf : Squarefree L then
    (∑' v : Roster42 s L sg, mell42 H (kernel42 (s.basis32 L v.val.1) sg v.val.2) *
      discrete42 (a.cols L sf v.val.1) sg x y v.val.2) +
      cont42 (a.lines L sf) (fun u => mell42 H (waveKernel sg u)) x y else 0

theorem ordinary (a : Ordinary s sg) {H : ℝ → ℂ} (h : Geometric42 H) :
    ∀ L, Squarefree L → Realizes 1 L sg H (a.spec H) := by
  intro L sf
  apply base
  intro x y hx hy
  obtain ⟨z,hz,e'⟩ := a.back L sf H h x y hx hy
  rw [Ordinary.spec,dif_pos sf,e']
  exact hz

theorem window (ξ t : ℝ) : Geometric42 (shiftTest (cutoff ξ) t) := by
  apply compact42 (modulate (mask ξ) (-t))
  intro u
  simp [modulate,osc23,shiftTest,cutoff]

theorem active_data (g : MX66.Scene) (i : g.I) :
    let l := g.selected i
    l.c.Prime ∧ l.e.Prime ∧ l.B=l.c.lcm l.e ∧ l.B.Coprime l.A := by
  have ht := g.valid (mem_sigma.mp i.val.property).1
  let b := i.val.val.1
  refine ⟨(g.aux _ ht.hc).1,(g.aux _ ht.he).1,?_,?_⟩
  · change Nat.lcm (b.c*b.d) (b.e*b.f) = Nat.lcm b.c b.e
    have hd : b.d=1 := ht.d1
    have hf : b.f=1 := ht.f1
    rw [hd,hf,mul_one,mul_one]
  · exact (ht.primitive (g.aux _ ht.hc).2.1 (g.aux _ ht.he).2.1).of_dvd_right
      (Nat.div_dvd_of_dvd ht.vd)

theorem sign (l : MX66.Lane) (n : Bool) : l.sg n=1 ∨ l.sg n= -1 := by
  cases n <;> cases h : l.flip <;> norm_num [MX66.Lane.sg,direction,h]

theorem active (R : References42) (r : Ready42 s) (g : MX66.Scene) (i : g.I)
    (w : Finset ℕ) (hw : w ⊆ (g.selected i).mask)
    (n : Bool) (H : ℕ) (j : MX66.Dy ((g.selected i).cut H)) (t : ℝ) :
    let l := g.selected i
    let F := shiftTest (cutoff (l.ξ (MX66.base j))) t
    Realizes l.B (MX66.factor w*l.P) (l.sg n) F
      (pair l.c l.e ((ofRef R r (sign l n)).spec F)) := by
  intro l F
  obtain ⟨hp,hq,hb,_⟩ := active_data g i
  have sf := MX66P.all_squarefree g i w hw
  change Squarefree (l.B*(MX66.factor w*l.P)) at sf
  change l.B=l.c.lcm l.e at hb
  rw [hb] at sf ⊢
  exact two hp hq (sign l n) sf (ordinary _ (window _ _))

theorem with_phase (R : References42) (r : Ready42 s) (g : MX66.Scene) (i : g.I)
    (w : Finset ℕ) (hw : w ⊆ (g.selected i).mask)
    (b : Bool) (H : ℕ) (j : MX66.Dy ((g.selected i).cut H)) (t : ℝ)
    (hm : 0 < m) (hn : 0 < n) :
    let l := g.selected i
    let W := MX66.factor w*l.P
    let F := shiftTest (cutoff (l.ξ (MX66.base j))) t
    geometricSide W (fun x y c => if c.Coprime l.B then
      atCusp W l.B c (l.sg b) x y / (√l.B:ℂ) else 0)
        (fun y => F (y/√l.B)) m n =
      turn W l.B n * pair l.c l.e ((ofRef R r (sign l b)).spec F) W m n := by
  intro l W F
  unfold F
  rw [restore_phase]
  exact congrArg (turn W l.B n * ·) ((active R r g i w hw b H j t).value hm hn)

end MX67
