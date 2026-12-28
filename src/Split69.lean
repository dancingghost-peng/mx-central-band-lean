import Expand69
open Finset Filter
noncomputable section
namespace MX69
open MX MX66G MX66J
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000
open DirichletCharacter
open MX54 (Ch prim LS)

open MX65 (down fiber)
variable {H X c q : ℕ} {F : Finset UVJ}

def adjusted (F : Finset UVJ) (c q : ℕ) (g : ℕ → ℂ) :=
  pairs F c q g -
    2*((B0 F q:ℂ)/(c*q).totient)*lin F q g +
    ((B0 F q:ℂ)/(c*q).totient)*((B0 F q:ℂ)/q.totient)*unitTrace q g

theorem expand [NeZero c] [NeZero q] (g : ℕ → ℂ) (hc : ∀ t ∈ F, (pn t).Coprime c) :
    ∑ y : (ZMod q)ˣ, (MX65.lifted c q y (pile F (c*q)):ℂ)*g (reprU y) =
    adjusted F c q g := by
  rw [adjusted,←quad g hc,←single (q:=q) g hc,←trace,
    mul_sum,mul_sum,←sum_sub_distrib,←sum_add_distrib]
  apply sum_congr rfl
  intro y _
  rw [MX65.expand_lift,pile_mass hc]
  push_cast
  ring

def diag (F : Finset UVJ) (q : ℕ) (g : ℕ → ℂ) :=
  ∑ t ∈ F, ∑ z ∈ F, if (pn t).Coprime q ∧ pn z = pn t then g (pn t%q) else 0

def off (F : Finset UVJ) (c q : ℕ) (g : ℕ → ℂ) :=
  ∑ t ∈ F, ∑ z ∈ F, if (pn t).Coprime q ∧ pn z ≠ pn t ∧ pn z%(c*q) = pn t%(c*q)
    then g (pn t%q) else 0

theorem separate (F : Finset UVJ) (c q : ℕ) (g : ℕ → ℂ) :
    pairs F c q g = off F c q g + diag F q g := by
  unfold pairs off diag
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro t _
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro z _
  by_cases e : pn z = pn t
  · simp [e]
  simp [e]

def correction (F : Finset UVJ) (c q : ℕ) (g : ℕ → ℂ) :=
    diag F q g - 2*((B0 F q:ℂ)/(c*q).totient)*lin F q g +
    ((B0 F q:ℂ)/(c*q).totient)*((B0 F q:ℂ)/q.totient)*unitTrace q g

def testHigh (i : Shape) (X q : ℕ) (y : ℕ) := MX19.high X q y i.m.test

def collect (H X d : ℕ) (i : Shape) (F : Finset UVJ)
    (w : Finset UVJ → ℕ → ℕ → (ℕ → ℂ) → ℂ) :=
  ∑ c ∈ MX66.bandPrimes X (MX66.poly H 1200), ∑ q ∈ modSet X d,
    ((MX48.Qs d).val q:ℂ) * w F c q (testHigh i X q)

theorem decompose {e : MX48.Ax} {u : Bool} {d : ℕ} (f : Frame H (box e u) d)
    (hl : 2*(MX66.poly H 1200:ℝ) ≤ MX66.speed H) (a b : Four) (X : ℕ) :
    let i := box e u
    let F := legs H X e a b u
    remainder H X d i F = collect H X d i F off + collect H X d i F correction := by
  intro i F
  unfold remainder collect
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro c hc
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro q hq
  have h0 := f.location.1
  have := (mem_Icc.mp (mem_filter.mp hq).1).1
  have hp : 0 < c ∧ 0 < q := ⟨(mem_filter.mp hc).2.1.pos,by omega⟩
  have : NeZero c := ⟨hp.1.ne'⟩
  have : NeZero q := ⟨hp.2.ne'⟩
  rw [←mul_add,highSum,dif_pos hp]
  congr 1
  have hh := expand (q:=q) (testHigh i X q) (show ∀ t ∈ F, (pn t).Coprime c from aux_cp f.h hl hc)
  apply hh.trans
  rw [adjusted,separate,correction]
  ring
end MX69
