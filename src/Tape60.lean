import Block60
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

def Lane.width (s : Lane) (H : ℕ) := 2*((Nat.log 2 (s.cut H)+1)*2^s.mask.card)
structure Tape (H : ℕ) (Q K f z : ℝ) (ι : Type) [Fintype ι] where
  s : ι → Lane
  phys : ∀ i, Physical H (s i)
  spec : ∀ i, Spectra H (s i)
  len : ∀ i, Lengths H Q K f z (s i)
  hh : 0 < H
  hp : 0 < Q
  hk : 0 < K
  axis : Q*K=(H:ℝ)^(1+f-z)
  room : Range59 f z
  upper : f ≤ 12/100
  lower : (H:ℝ)^(26/100:ℝ) ≤ K
  zmax : z ≤ 1
  tags : ((∑ i, (s i).width H : ℕ):ℝ) ≤ T H*((H:ℝ)^z)^2

variable {H : ℕ} {Q K f z : ℝ} {ι : Type} [Fintype ι]
namespace Tape
variable (t : Tape H Q K f z ι)

abbrev Tag := Σ i : ι, Bool × Dy ((t.s i).cut H) × ↥((t.s i).mask.powerset)
abbrev Line := Σ i : ι, ↥((t.s i).E)
abbrev Pt := Σ a : t.Line, ↥((t.s a.1).good)

def bin (b : t.Tag) := (t.s b.1).block (t.phys b.1) (t.spec b.1) b.2.1 b.2.2.1
  (mem_powerset.mp b.2.2.2.property)
def sign (b : t.Tag) : ℂ := (-1:ℂ)^b.2.2.2.val.card*(t.s b.1).coeff
def point (p : t.Pt) := (t.s p.1.1).row (t.phys p.1.1) p.1.2.property p.2.property
def wt (p : t.Pt) := (t.s p.1.1).coeff * (((t.s p.1.1).K.val p.2.val):ℂ)
def sum := ∑ p : t.Pt, t.wt p * (t.point p).uncut

theorem number : (Fintype.card t.Tag:ℝ) ≤ T H*((H:ℝ)^z)^2 := by
  simpa [Tag,Fintype.card_sigma,Fintype.card_prod,Lane.width,Dy] using t.tags

theorem weight (p : t.Pt) : ‖t.wt p‖ ≤ 1 := by
  rw [wt,norm_mul]
  exact mul_le_one₀ (t.s p.1.1).wt (norm_nonneg _) (MX50.shape_le _ _)

theorem wtBin (b : t.Tag) : ‖t.sign b‖ ≤ 1 := by
  simpa [sign,norm_mul,norm_pow] using (t.s b.1).wt

theorem line_count :
    (Fintype.card t.Line:ℝ) ≤ (T H)^3*((H:ℝ)^z)^2*((H:ℝ)^f)^2 := by
  have h : (Fintype.card ι:ℝ) ≤ T H*((H:ℝ)^z)^2 := by
    apply le_trans _ t.tags
    have hu (i : ι) : 1 ≤ (t.s i).width H := by unfold Lane.width; exact Nat.one_le_iff_ne_zero.mpr (by positivity)
    exact_mod_cast (by simpa using sum_le_sum (s:=univ) (fun i _ => hu i) :
      Fintype.card ι ≤ ∑ i, (t.s i).width H)
  have he (i : ι) : ((t.s i).E.card:ℝ) ≤ (T H*(H:ℝ)^f)^2 := by
    have he : (t.s i).E.card ≤ (2*(t.s i).U+1)^2 := by
      apply le_trans (card_filter_le ..)
      rw [card_product,sq]
      exact Nat.mul_le_mul ((card_le_card (erase_subset ..)).trans (card_range _).le)
        ((card_le_card (erase_subset ..)).trans (card_range _).le)
    have hf : (2:ℝ)*(t.s i).U+1 ≤ T H*(H:ℝ)^f := by
      have : (1:ℝ) ≤ (t.s i).U := by exact_mod_cast (t.len i).hu
      linarith [(t.len i).small]
    apply le_trans (Nat.cast_le.mpr he)
    push_cast
    gcongr
  rw [Fintype.card_sigma,Nat.cast_sum]
  simp only [Fintype.card_coe]
  apply (sum_le_sum (s:=univ) (fun i _ => he i)).trans
  rw [sum_const,card_univ,nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_right h (sq_nonneg _)).trans
  exact le_of_eq (by ring)

variable [Nonempty t.Tag]
def grid : Grid H Q K f z where
  I := univ.image (enc (ι:=t.Tag))
  d := fun i => t.bin (dec i)
  w := fun i => t.sign (dec i)
  g := fun i => (t.s (dec (ι:=t.Tag) i).1).g
  hp := t.hp
  hk := t.hk
  axis := t.axis
  room := t.room
  count := (Nat.cast_le.mpr card_image_le).trans (by rw [card_univ];exact t.number)
  coeff := fun _ _ => t.wtBin _
  small := by
    intro i _
    let b : t.Tag := dec i
    change ((t.s b.1).U:ℝ) ≤ _
    have := (t.len b.1).small
    unfold T at this
    linarith [Nat.cast_nonneg (α:=ℝ) (t.s b.1).U]
  lengths := fun i _ => (t.s (dec (ι:=t.Tag) i).1).bounds (t.phys _) (t.spec _) (t.len _)
    t.hp t.hk _ _ _
end Tape

end MX60
