import Boundary
open Finset
noncomputable section
namespace MX19
set_option autoImplicit false
set_option maxHeartbeats 2000000

open MX
def digit (W a x : ℕ) := W*x/a
def Inside (a x : ℕ) := 0 < a ∧ a ≤ x ∧ x < 2*a

theorem digit_range {W a x : ℕ} (h : Inside a x) (hw : 0 < W) :
    digit W a x < 2*W := by
  rw [digit,Nat.div_lt_iff_lt_mul h.1]
  calc
    _ < W*(2*a) := Nat.mul_lt_mul_of_pos_left h.2.2 hw
    _ = _ := by ring

theorem digit_ratio {W a x y : ℕ} (hx : Inside a x) (hy : Inside a y)
    (he : digit W a x = digit W a y) : W*x ≤ (W+1)*y := by
  have hi : W*x < (digit W a x+1)*a :=
    (Nat.div_lt_iff_lt_mul hx.1).mp (Nat.lt_succ_self _)
  rw [he,add_mul,one_mul] at hi
  have hv : digit W a y * a ≤ W*y := Nat.div_mul_le_self _ _
  rw [add_mul,one_mul]
  exact hi.le.trans (Nat.add_le_add hv hy.2.1)

abbrev Key := ℕ × (ℕ × ℕ) × (ℕ × ℕ)

/-- Ambient records include the portions outside the two product endpoints. -/
structure Grid where
  all : Finset Four
  labels : Finset ℕ
  label : Four → ℕ
  base : ℕ → Four
  W : ℕ
  hw : 0 < W
  member : ∀ x ∈ all, label x ∈ labels
  span : ∀ x ∈ all, let b := base (label x)
                    Inside b.u x.u ∧ Inside b.j x.j ∧ Inside b.k x.k ∧ Inside b.v x.v

namespace Grid
variable (g : Grid)
def key (x : Four) : Key :=
  let a := g.base (g.label x)
  (g.label x,(digit g.W a.u x.u,digit g.W a.j x.j),(digit g.W a.k x.k,digit g.W a.v x.v))

def keys := g.all.image g.key
def cell (k : Key) := g.all.filter (fun x => g.key x = k)

theorem count : g.keys.card ≤ g.labels.card*(2*g.W)^4 := by
  let s := range (2*g.W)
  have hs : g.keys ⊆ g.labels ×ˢ (s ×ˢ s) ×ˢ (s ×ˢ s) := by
    intro k hk
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hk
    obtain ⟨h1,h2,h3,h4⟩ := g.span x hx
    simp only [mem_product,key,s,mem_range]
    exact ⟨g.member x hx,⟨digit_range h1 g.hw,digit_range h2 g.hw⟩,
      digit_range h3 g.hw,digit_range h4 g.hw⟩
  apply (card_le_card hs).trans
  simp only [card_product,s,card_range]
  exact le_of_eq (by ring)

theorem ratio {x y : Four} (hx : x ∈ g.all) (hy : y ∈ g.all)
    (he : g.key x = g.key y) :
    g.W^4 * x.prod ≤ (g.W+1)^4 * y.prod := by
  obtain ⟨e,h1,h2⟩ := (show g.label x = g.label y ∧ (g.key x).2.1 = (g.key y).2.1 ∧
    (g.key x).2.2 = (g.key y).2.2 from by simpa only [Prod.mk.injEq,key] using he)
  have hs := g.span x hx
  simp only [key,e,Prod.mk.injEq] at h1 h2
  rw [e] at hs
  obtain ⟨a,b,c,d⟩ := hs
  obtain ⟨i,j,k,l⟩ := g.span y hy
  have r := Nat.mul_le_mul (Nat.mul_le_mul (digit_ratio c k h2.1) (digit_ratio b j h1.2))
    (Nat.mul_le_mul (digit_ratio a i h1.1) (digit_ratio d l h2.2))
  unfold Four.prod
  convert r using 1 <;> ring

theorem close {x y : Four} (hx : x ∈ g.all) (hy : y ∈ g.all)
    (he : g.key x = g.key y) : g.W*x.prod ≤ (g.W+15)*y.prod := by
  have hp := g.hw
  have hr := g.ratio hx hy he
  have hu : (g.W+1)^4 ≤ g.W^3*(g.W+15) := by
    have ha : 1 ≤ g.W := hp
    have hb : g.W ≤ g.W^2 := by nlinarith
    have hc : g.W^2 ≤ g.W^3 := by nlinarith
    nlinarith
  refine Nat.le_of_mul_le_mul_left ?_ (show 0 < g.W^3 by positivity)
  calc
    _ = g.W^4 * x.prod := by ring
    _ ≤ _ := hr.trans (Nat.mul_le_mul_right y.prod hu)
    _ = _ := by ring

def active (lo t : ℕ) := g.all.filter fun x => lo < x.prod ∧ x.prod ≤ t
def good (lo t : ℕ) := g.keys.filter fun k => ∀ x ∈ g.cell k, lo < x.prod ∧ x.prod ≤ t
def fringe (lo t : ℕ) := (g.active lo t).filter fun x => g.key x ∉ g.good lo t

theorem fringe_loc {lo t : ℕ} {x : Four} (hx : x ∈ g.fringe lo t) :
    x.prod ∈ Icc lo (lo + 15*t/g.W) ∪ Icc (t-15*t/g.W) t := by
  obtain ⟨hx,hb⟩ := mem_filter.mp hx
  obtain ⟨ha,hl,ht⟩ := mem_filter.mp hx
  have hi : g.key x ∈ g.keys := mem_image_of_mem _ ha
  have hn : ¬ ∀ y ∈ g.cell (g.key x), lo < y.prod ∧ y.prod ≤ t :=
    fun h => hb (mem_filter.mpr ⟨hi,h⟩)
  push Not at hn
  obtain ⟨y,hy,he⟩ := hn
  obtain ⟨hy,eq⟩ := mem_filter.mp hy
  by_cases h : lo < y.prod
  · have eh := he h
    have r := g.close hy ha eq
    have r' : t-x.prod ≤ 15*t/g.W := by
      rw [Nat.le_div_iff_mul_le g.hw,Nat.sub_mul, Nat.sub_le_iff_le_add]
      nlinarith
    exact mem_union_right _ (mem_Icc.mpr ⟨by omega,ht⟩)
  · have r := g.close ha hy eq.symm
    have r' : x.prod-lo ≤ 15*t/g.W := by
      rw [Nat.le_div_iff_mul_le g.hw,Nat.sub_mul,Nat.sub_le_iff_le_add]
      nlinarith
    exact mem_union_left _ (mem_Icc.mpr ⟨hl.le,by omega⟩)
end Grid
end MX19
