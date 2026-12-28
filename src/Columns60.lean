import Rows60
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

variable [Nonempty t.Pt]

theorem fibre_eq {y : t.Line} {i : ℕ} (hi : i ∈ t.rows.I.filter (fun i => t.key i=enc y)) :
    ∃ k : ↥((t.s y.1).good), i = enc (ι:=t.Pt) ⟨y,k⟩ := by
  obtain ⟨hm,h⟩ := mem_filter.mp hi
  have he : (dec (ι:=t.Pt) i).1 = y := enc_inj h
  subst y
  exact ⟨(dec (ι:=t.Pt) i).2,(t.rows_mem hm).symm⟩

def column (y : t.Line) :
    Column t.rows (t.rows.I.filter (fun i => t.key i=enc y)) Q (T H) where
  K := (t.s y.1).K.n
  P := (t.s y.1).P
  m := -((t.s y.1).A:ℤ)*(t.s y.1).D y.2
  hk := (t.s y.1).K.pos
  hp := (t.s y.1).hp
  nz := by
    rw [(t.s y.1).arg_abs y.2.property]
    exact Nat.mul_pos (t.s y.1).ha ((t.s y.1).lab_pos y.2.property)
  divs := by
    rw [(t.s y.1).arg_abs y.2.property]
    apply ((t.spec y.1).dd _ (mem_image_of_mem (t.s y.1).lab y.2.property)).trans
    exact (t.spec y.1).cost.trans (rpow_le_rpow_of_exponent_le
      (by exact_mod_cast t.hh : 1 ≤ (H:ℝ)) (by unfold eps;norm_num))
  inj := by
    intro i hi j hj he
    obtain ⟨a,rfl⟩ := t.fibre_eq hi
    obtain ⟨b,rfl⟩ := t.fibre_eq hj
    simp only [rows,dec_enc] at he
    have h : a=b := Subtype.ext he
    rw [h]
  per := by
    intro i hi
    obtain ⟨a,rfl⟩ := t.fibre_eq hi
    simp only [rows,dec_enc];rfl
  arg := by
    intro i hi
    obtain ⟨a,rfl⟩ := t.fibre_eq hi
    simp only [rows,dec_enc];rfl
  range := by
    intro i hi
    obtain ⟨a,rfl⟩ := t.fibre_eq hi
    simp only [rows,dec_enc]
    exact ((t.s y.1).basic (mem_filter.mp a.property).1).2
  ampl := by
    intro i hi
    obtain ⟨a,rfl⟩ := t.fibre_eq hi
    simp only [rows,dec_enc]
    exact (mul_le_of_le_one_left (t.s y.1).posY.le
      (t.weight ⟨y,a⟩)).trans (t.len y.1).hY

theorem key_mem {i : ℕ} (hi : i ∈ t.rows.I.image t.key) : ∃ y : t.Line, i=enc y := by
  obtain ⟨n,_,rfl⟩ := mem_image.mp hi
  exact ⟨(dec (ι:=t.Pt) n).1,rfl⟩

def columns : Columns t.rows Q K f z where
  key := t.key
  data := by
    intro i hi
    let y := Classical.choose (t.key_mem hi)
    have he : i=enc y := Classical.choose_spec (t.key_mem hi)
    rw [he]
    exact t.column y
  count := by
    have hs : t.rows.I.image t.key ⊆ univ.image (enc (ι:=t.Line)) := by
      intro i hi
      obtain ⟨y,rfl⟩ := t.key_mem hi
      exact mem_image_of_mem _ (mem_univ y)
    apply le_trans (Nat.cast_le.mpr ((card_le_card hs).trans card_image_le))
    rw [card_univ];exact t.line_count
  upper := t.upper
  lower := t.lower
end Tape

end MX60
