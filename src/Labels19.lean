import Global19
open Finset
noncomputable section
namespace MX19
set_option autoImplicit false
set_option maxHeartbeats 2000000

open MX
open scoped Classical
def roughAxis (H a b : ℕ) :=
  (Ico a b).filter (fun n => 1 < n ∧ ∀ p : ℕ, p ∈ n.primeFactors → (H:ℝ)^(13/100:ℝ) < p)

def tileRows (H : ℕ) (a b : Four) :=
  (((roughAxis H a.u b.u ×ˢ roughAxis H a.v b.v) ×ˢ
     (roughAxis H a.k b.k ×ˢ roughAxis H a.j b.j))).image (fun z => glue z.1 z.2)

theorem tile_mem {H : ℕ} {a b x : Four} :
    x ∈ tileRows H a b ↔
    (x.u ∈ roughAxis H a.u b.u ∧ x.v ∈ roughAxis H a.v b.v) ∧
    (x.k ∈ roughAxis H a.k b.k ∧ x.j ∈ roughAxis H a.j b.j) := by
  constructor
  · intro h
    obtain ⟨z,hz,rfl⟩ := mem_image.mp h
    simp only [mem_product] at hz
    exact hz
  · intro h
    exact mem_image.mpr ⟨(out x,inn x),by simp only [mem_product]; exact h,rfl⟩

structure Labels (H : ℕ) where
  I : Finset ℕ
  a : ℕ → Four
  b : ℕ → Four
  scale : ∀ i ∈ I, let f := a i; let g := b i
                   (0 < f.u ∧ g.u ≤ 2*f.u) ∧ (0 < f.j ∧ g.j ≤ 2*f.j) ∧
                   (0 < f.k ∧ g.k ≤ 2*f.k) ∧ (0 < f.v ∧ g.v ≤ 2*f.v)
  unique : ∀ i ∈ I, ∀ j ∈ I, ∀ x ∈ tileRows H (a i) (b i),
            x ∈ tileRows H (a j) (b j) → i = j

namespace Labels
variable {H W : ℕ} (l : Labels H)
def rows := l.I.biUnion (fun i => tileRows H (l.a i) (l.b i))
def tag (x : Four) :=
  if h : ∃ i ∈ l.I, x ∈ tileRows H (l.a i) (l.b i) then Classical.choose h else 0

theorem tag_mem {x : Four} (h : x ∈ l.rows) :
    l.tag x ∈ l.I ∧ x ∈ tileRows H (l.a (l.tag x)) (l.b (l.tag x)) := by
  have he := mem_biUnion.mp h
  rw [tag,dif_pos he]
  exact Classical.choose_spec he

theorem axis_span {a b x : ℕ} (h : x ∈ roughAxis H a b)
    (hh : 0 < a ∧ b ≤ 2*a) : Inside a x := by
  obtain ⟨ha,hb⟩ := mem_Ico.mp (mem_filter.mp h).1
  exact ⟨hh.1,ha,hb.trans_le hh.2⟩

def grid (hw : 0 < W) : Grid where
  all := l.rows
  labels := l.I
  label := l.tag
  base := l.a
  W := W
  hw := hw
  member := fun _ h => (l.tag_mem h).1
  span := by
    intro x hx
    obtain ⟨hm,hs⟩ := l.tag_mem hx
    obtain ⟨⟨a,d⟩,c,b⟩ := tile_mem.mp hs
    obtain ⟨ha,hb,hc,hd⟩ := l.scale _ hm
    exact ⟨axis_span a ha,axis_span b hb,axis_span c hc,axis_span d hd⟩

theorem labelled (hw : 0 < W) : Labelled (l.grid hw) := by
  intro x hx y hy he
  change l.tag x = l.tag y at he
  obtain ⟨hi,ha⟩ := l.tag_mem hx
  have hb := (l.tag_mem hy).2
  rw [← he] at hb
  let z := glue (out x) (inn y)
  have hz : z ∈ tileRows H (l.a (l.tag x)) (l.b (l.tag x)) :=
    tile_mem.mpr ⟨(tile_mem.mp ha).1,(tile_mem.mp hb).2⟩
  have hm : z ∈ l.rows := mem_biUnion.mpr ⟨_,hi,hz⟩
  exact ⟨hm,l.unique _ (l.tag_mem hm).1 _ hi z (l.tag_mem hm).2 hz⟩

def lower (H : ℕ) := ⌊(H:ℝ)/(logScale H)^20⌋₊
def actual (hw : 0 < W) : Support H where
  rows := (l.grid hw).active (lower H) (H/2)
  valid := by
    intro x hx
    obtain ⟨hm,hl,ht⟩ := mem_filter.mp hx
    obtain ⟨⟨a,d⟩,c,b⟩ := tile_mem.mp (l.tag_mem hm).2
    have hr (u v i : ℕ) (h : i ∈ roughAxis H u v) : Rough ((H:ℝ)^(13/100:ℝ)) i := by
      exact (mem_filter.mp h).2
    exact ⟨hr _ _ _ a,hr _ _ _ b,hr _ _ _ c,hr _ _ _ d,Nat.lt_of_floor_lt hl,ht⟩

theorem U3_grid (hw : 0 < W) {X t : ℕ} {Q : Finset ℕ}
    (ht : t ≤ H/2) (hx : t < X) (hq : ∀ q ∈ Q, 1 < q ∧ X.Coprime q)
    (c : ∀ k, Cover ((l.grid hw).cell k) Q) :
    ∑ q ∈ Q, |prefixSum (modelError (R4 (l.actual hw)) X q) t| ≤
    Real.sqrt ((l.I.card:ℝ)*(2*W)^4 *
      ∑ k ∈ (l.grid hw).good (lower H) t, ((l.grid hw).bill c X k)^2)
        + (l.grid hw).endpoint Q X t :=
  (l.grid hw).prefix_charge (l.actual hw) rfl (l.labelled hw) ht hx hq c
end Labels
end MX19
