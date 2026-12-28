import Walls82
open Finset Filter
noncomputable section
namespace MX82
open MX Real MX79
open MX80 MX81
open MeasureTheory
open scoped FourierTransform ComplexConjugate
open MX53 (tau tn)
open MX76 (Env slack76 environs)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
variable {H X M N m n p q r g t a b k s w v l u i j d : ℕ}
variable {P Q S : Finset ℕ} {G A B U : ℝ} {c f : ℕ → ℝ}

def inputs (H : ℕ) (B : ℝ) := (Icc 1 ⌊gate H⌋₊) ×ˢ scales H B ×ˢ scales H B
def space (H : ℕ) (B : ℝ) := Icc 1 ⌊2*top H B⌋₊
theorem space_pos (hq : q∈space H B) : 0<q := (mem_Icc.mp hq).1

theorem cover_q (h : Stage H B) (hq : q∈box H B) :
    q ∈ space H B ∧ wraps q ∈ scales H B ∧ bump (q/wraps q)=1 := by
  have hh := top_box h hq
  obtain ⟨h₀,h₁,h₂⟩ := wraps_inside (pos_q hq)
  have ht : (q:ℝ) ≤ 2*top H B := by linarith [Nat.cast_nonneg (α:=ℝ) q]
  exact ⟨mem_Icc.mpr ⟨pos_q hq,Nat.le_floor ht⟩,mem_image_of_mem _ hq,
    bump_one ((le_div_iff₀ h₀).mpr h₁) ((div_le_iff₀ h₀).mpr h₂)⟩

theorem log_degree (h : Stage H B) (hm : margin H B) (hq : q∈box H B) :
    Nat.log 2 q < ⌊2*logScale H⌋₊+1 := by
  apply Nat.lt_succ_of_le
  apply Nat.le_floor
  rw [←Real.natFloor_logb_natCast]
  push_cast
  have hz : 1 ≤ (q:ℝ) := by exact_mod_cast pos_q hq
  apply (Nat.floor_le (Real.logb_nonneg (by norm_num : (1:ℝ)<2) hz)).trans
  rw [Real.logb,div_le_iff₀ (Real.log_pos (by norm_num))]
  have ha := Real.log_le_log (by positivity : (0:ℝ)<q) ((top_box h hq).trans (small_top h hm))
  have hb : 1/2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  linarith [h.room.lo,mul_le_mul_of_nonneg_left hb h.room.pos.le]

def boxes (H : ℕ) (i : ℕ × Bool) : ℝ :=
  if i.2 then 5/6*2^i.1 else 5/4*2^i.1

theorem scale_count (h : Stage H B) (hm : margin H B) :
    ((scales H B).card:ℝ) ≤ logScale H ^ 2 := by
  let F := range (⌊2*logScale H⌋₊+1) ×ˢ (univ : Finset Bool)
  have hs : scales H B ⊆ F.image (boxes H) := by
    intro x hx
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hx
    let j := Nat.log 2 q
    have hi : ∀ b : Bool, (j,b) ∈ F :=
      fun b => mem_product.mpr ⟨mem_range.mpr (log_degree h hm hq),mem_univ _⟩
    unfold wraps
    dsimp only
    split
    · exact mem_image.mpr ⟨_,hi true,rfl⟩
    · exact mem_image.mpr ⟨_,hi false,rfl⟩
  apply (Nat.cast_le.mpr ((card_le_card hs).trans card_image_le)).trans
  simp only [F,card_product,card_range,card_univ,Fintype.card_bool,Nat.cast_mul,Nat.cast_add,
    Nat.cast_one,Nat.cast_ofNat]
  have hp := h.room.pos
  nlinarith [Nat.floor_le (by positivity : 0≤2*logScale H), h.room.large]

end MX82

