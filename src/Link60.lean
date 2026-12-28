import Sieve60
import Slot60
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

variable [Nonempty t.Pt]
def layout : Layout t.grid t.rows where
  sieve := t.sieve
  index := t.index
  toSlot := t.slot_bij
  localData := by
    intro s hs
    obtain ⟨p,n,i,l,_,rfl⟩ := t.unpack_mem _ hs
    simp only [t.pack_index]
    simp only [rows,grid,pack,dec_enc]
    let a := t.s p.1.1
    have hp := a.hp
    have hk := (a.basic (mem_filter.mp p.2.property).1).1
    refine ⟨(Nat.mul_div_cancel p.2.val hp).symm,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
      a.argument p.1.2.property n,?_⟩
    change a.coeff*(a.K.val p.2.val:ℂ) =
      (-1:ℂ)^(∅ : Finset ℕ).card*a.coeff * (phi a.K a.P).f (log (p.2.val*a.P:ℕ))
    rw [phi_value a.K hp hk,card_empty,pow_zero,one_mul]
end Tape

theorem tape_bound :
    ∃ C D : ℝ, 0 ≤ C ∧ 0 ≤ D ∧ ∀ᶠ H : ℕ in atTop, ∀ {Q K f z : ℝ}
      {ι : Type} [Fintype ι] (t : Tape H Q K f z ι),
      ‖t.sum‖ ≤ C*(H:ℝ)^(-save)*reference Q K ((H:ℝ)^z) + D/(H:ℝ)^32 := by
  obtain ⟨C,D,hc,hd,h⟩ := full59
  refine ⟨C,D,hc,hd,?_⟩
  filter_upwards [h] with H hh
  intro Q K f z ι _ t
  cases isEmpty_or_nonempty t.Pt with
  | inl he =>
    have := t.hp
    have := t.hk
    have := t.hh
    have hzero : t.sum=0 := by simp [Tape.sum]
    rw [hzero,norm_zero]
    unfold reference
    positivity
  | inr he =>
    let : Nonempty t.Pt := he
    let p := Classical.choice he
    let : Nonempty t.Tag := ⟨t.codeTag p false ⟨0,by omega⟩⟩
    rw [←t.full_eq]
    exact hh t.grid t.rows t.layout t.columns

end MX60
