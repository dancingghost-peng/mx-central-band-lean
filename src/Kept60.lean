import Cell60
open Finset Filter
noncomputable section
namespace MX60
open MX59 MX49
open MX MX18 MX19 MX19.Estimate MX19.Estimate.Spec MX58
open scoped FourierTransform ContDiff Classical SchwartzMap
open Real MeasureTheory FourierTransform
set_option autoImplicit false
set_option maxHeartbeats 5400000
set_option maxRecDepth 18000

variable {H : ℕ} {Q K f z : ℝ} {ι : Type} [Fintype ι]
namespace Tape
variable (t : Tape H Q K f z ι)

variable [Nonempty t.Tag]

def kept := t.grid.cells \ t.omitSet

theorem kept_iff (b : t.Tag) (x : MX59.Pair) (l k : ℕ) :
    t.cell b x l (k*(t.s b.1).P) ∈ t.kept ↔
    x ∈ (t.s b.1).E ∧ l ∈ band ((t.s b.1).cut H) b.2.2.1.val ∧
    k ∈ (t.s b.1).good ∧ b.2.2.2.val = ∅ := by
  rw [kept,Finset.mem_sdiff,omitSet,mem_filter,t.bad_cell,t.live_iff]
  constructor
  · rintro ⟨h,hu⟩
    obtain ⟨hx,hl,hk,hg,hw⟩ := h
    have he := not_nonempty_iff_eq_empty.mp (fun he => hu ⟨⟨hx,hl,hk,hg,hw⟩,he⟩)
    refine ⟨hx,hl,mem_filter.mpr ⟨hk,hg,?_⟩,subset_empty.mp (he ▸ hw)⟩
    by_contra hn
    exact ((masked (t.s b.1).posR hg).mpr hn).ne_empty he
  · rintro ⟨hx,hl,hk,he⟩
    obtain ⟨ha,hb,hc⟩ := mem_filter.mp hk
    exact ⟨⟨hx,hl,ha,hb,by rw [he];exact empty_subset _⟩,
      fun h => (masked (t.s b.1).posR hb).mp h.2 hc⟩

def codeTag (p : t.Pt) (n : Bool) (i : Dy ((t.s p.1.1).cut H)) : t.Tag :=
  ⟨p.1.1,n,i,∅,mem_powerset.mpr (empty_subset _)⟩
def pack (p : t.Pt) (n : Bool) (i : Dy ((t.s p.1.1).cut H)) (l : ℕ) :=
  t.cell (t.codeTag p n i) p.1.2.val l (p.2.val*(t.s p.1.1).P)

theorem pack_mem (p : t.Pt) (n : Bool) (i : Dy ((t.s p.1.1).cut H)) (l : ℕ)
    (hl : l ∈ band ((t.s p.1.1).cut H) i) : t.pack p n i l ∈ t.kept :=
  (t.kept_iff (t.codeTag p n i) _ _ _).mpr ⟨p.1.2.property,hl,p.2.property,rfl⟩

theorem unpack_mem (s : MX59.Index) (hs : s ∈ t.kept) :
    ∃ (p : t.Pt) (n : Bool) (i : Dy ((t.s p.1.1).cut H)) (l : ℕ),
      l ∈ band ((t.s p.1.1).cut H) i ∧ s = t.pack p n i l := by
  obtain ⟨b,x,l,k,rfl⟩ := t.split_cell s (Finset.mem_sdiff.mp hs).1
  obtain ⟨hx,hl,hk,hw⟩ := (t.kept_iff b x l k).mp hs
  rcases b with ⟨a,n,i,⟨w,hw'⟩⟩
  change w = ∅ at hw
  subst w
  exact ⟨⟨⟨a,x,hx⟩,k,hk⟩,n,i,l,hl,rfl⟩

def numberOf (b : t.Tag) (x : MX59.Pair) (c : ℕ) : ℕ :=
  let i := b.1
  let k := c/(t.s i).P
  if h : x ∈ (t.s i).E ∧ k ∈ (t.s i).good then
    enc (ι:=t.Pt) ⟨⟨i,x,h.1⟩,k,h.2⟩ else 0
def index (s : MX59.Index) : ℕ := t.numberOf (t.tag s) s.2.1 s.2.2.2

theorem pack_index (p : t.Pt) (n : Bool) (i : Dy ((t.s p.1.1).cut H)) (l : ℕ) :
    t.index (t.pack p n i l) = enc p := by
  rcases p with ⟨⟨a,⟨x,hx⟩⟩,⟨k,hk⟩⟩
  rw [index,pack,tag_cell]
  simp only [numberOf,codeTag,cell,Nat.mul_div_cancel _ (t.s a).hp,
    hx,hk,and_self,dif_pos]
end Tape

end MX60
