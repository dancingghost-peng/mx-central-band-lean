import Tape60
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

abbrev cell (b : t.Tag) (x : MX59.Pair) (l c : ℕ) : MX59.Index := ⟨enc b,x,l,c⟩
abbrev reset (b : t.Tag) (w : Finset ℕ) (h : w ⊆ (t.s b.1).mask) : t.Tag :=
  ⟨b.1,b.2.1,b.2.2.1,w,mem_powerset.mpr h⟩
abbrev clean (b : t.Tag) : t.Tag := t.reset b ∅ (empty_subset _)

theorem cell_iff (b : t.Tag) (x : MX59.Pair) (l c : ℕ) :
    t.cell b x l c ∈ t.grid.cells ↔
    x ∈ (t.s b.1).E ∧ l ∈ band ((t.s b.1).cut H) b.2.2.1.val ∧
      c ∈ (t.s b.1).mods ∧ 0 < c ∧ factor b.2.2.2.val*(t.s b.1).P ∣ c ∧
      c.Coprime (t.s b.1).B := by
  have h : enc b ∈ t.grid.I := mem_image_of_mem _ (mem_univ b)
  unfold cell
  rw [Grid.cells,mem_sigma, and_iff_right h]
  change (x,l,c) ∈ (t.bin (dec (enc b))).cells ↔ _
  rw [dec_enc,Block.cells,mem_product,mem_product,mem_filter]
  rfl

theorem live_iff (b : t.Tag) (x : MX59.Pair) (l k : ℕ) :
    t.cell b x l (k*(t.s b.1).P) ∈ t.grid.cells ↔
    x ∈ (t.s b.1).E ∧ l ∈ band ((t.s b.1).cut H) b.2.2.1.val ∧
    k ∈ (t.s b.1).K.span ∧ k.Coprime (t.s b.1).B ∧
    b.2.2.2.val ⊆ hit (t.s b.1).R (t.s b.1).B k := by
  rw [t.cell_iff]
  have hp := (t.s b.1).hp
  rw [Nat.coprime_mul_iff_left,and_iff_left (t.s b.1).aux.symm,
    Nat.mul_dvd_mul_iff_right hp,factor_iff (mem_powerset.mp b.2.2.2.property)]
  constructor
  · rintro ⟨he,hl,hm,-,hs,hc⟩
    obtain ⟨k',h',e⟩ := mem_image.mp hm
    have := Nat.eq_of_mul_eq_mul_right hp e
    subst k'
    exact ⟨he,hl,h',hc,hs⟩
  · rintro ⟨he,hl,hk,hc,hs⟩
    exact ⟨he,hl,mem_image_of_mem _ hk,Nat.mul_pos ((t.s b.1).basic hk).1 hp,hs,hc⟩

theorem split_cell (s : MX59.Index) (h : s ∈ t.grid.cells) :
    ∃ (b : t.Tag) (x : MX59.Pair) (l k : ℕ), s = t.cell b x l (k*(t.s b.1).P) := by
  obtain ⟨i,x,l,c⟩ := s
  have hi : i ∈ univ.image (enc (ι:=t.Tag)) := (mem_sigma.mp h).1
  obtain ⟨b,_,rfl⟩ := mem_image.mp hi
  have hm := ((t.cell_iff b x l c).mp h).2.2.1
  obtain ⟨k,_,rfl⟩ := mem_image.mp hm
  exact ⟨b,x,l,k,rfl⟩

def tag (s : MX59.Index) : t.Tag := dec s.1
def bad (s : MX59.Index) : Finset ℕ :=
  let a := t.s (t.tag s).1
  hit a.R a.B (s.2.2.2/a.P)
def omitSet := t.grid.cells.filter fun s => (t.bad s).Nonempty
def reps := t.omitSet.filter fun s => (t.tag s).2.2.2.val = ∅
def parse (s : MX59.Index) : Σ _ : MX59.Index, Finset ℕ :=
  ⟨⟨enc (t.clean (t.tag s)),s.2⟩,(t.tag s).2.2.2.val⟩

@[simp] theorem tag_cell (b : t.Tag) (x : MX59.Pair) (l c : ℕ) :
    t.tag (t.cell b x l c) = b := dec_enc b

theorem bad_cell (b : t.Tag) (x : MX59.Pair) (l k : ℕ) :
    t.bad (t.cell b x l (k*(t.s b.1).P)) = hit (t.s b.1).R (t.s b.1).B k := by
  unfold bad
  rw [tag_cell];dsimp only [cell];rw [Nat.mul_div_cancel _ (t.s b.1).hp]

theorem parse_cell (b : t.Tag) (x : MX59.Pair) (l c : ℕ) :
    t.parse (t.cell b x l c) = ⟨t.cell (t.clean b) x l c,b.2.2.2.val⟩ := by
  exact congrArg (fun a : t.Tag => (⟨t.cell (t.clean a) x l c,a.2.2.2.val⟩ :
    Σ _ : MX59.Index, Finset ℕ)) (t.tag_cell b x l c)
end Tape

end MX60
