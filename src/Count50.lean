import Multi50
open Finset Filter
noncomputable section
namespace MX50
open MX MX18 MX19 MX19.Estimate MX48 MX49
open scoped FourierTransform ContDiff Classical
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 18000
open Real
variable {H W X i d R : ℕ} {hw : 0 < W} {κ : Key} {Q : Finset ℕ} {hq : ∀ q ∈ Q, 1 < q}


def rate (H i d : ℕ) : ℝ := ((N H i).n:ℝ)/(Qs d).n
theorem rpos (H i d : ℕ) : 0 ≤ rate H i d := by unfold rate; positivity
theorem r_count (hw : 0 < W) (κ : Key) (hq : ∀ q ∈ Q, 1 < q) (R : ℕ) :
    let h := cover H i hw X κ hq d
    (((records h R).image Rec.r).card:ℝ) ≤ 16*rate H i d := by
  let m := ⌊8 * rate H i d⌋₊
  intro h
  have hb : (records h R).image Rec.r ⊆ (frequencies m).erase 0 := by
    intro r hr
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hr
    obtain ⟨hf,hb,_⟩ := rec_info hx
    have hm : x.r.natAbs ≤ m := by
      apply Nat.le_floor
      rw [rate,← mul_div_assoc,le_div_iff₀ (by exact_mod_cast (Qs d).pos : (0:ℝ)<(Qs d).n)]
      exact_mod_cast hb
    exact mem_erase.mpr ⟨by omega,mem_Icc.mpr (by omega)⟩
  have he := card_le_card hb
  rw [Tile.card_freq] at he
  have hl : (m:ℝ) ≤ 8*rate H i d := Nat.floor_le (mul_nonneg (by norm_num) (rpos ..))
  linarith [show (((records h R).image Rec.r).card:ℝ) ≤ 2*m by exact_mod_cast he]

theorem j_count (H i : ℕ) (hw : 0 < W) (X : ℕ) (κ : Key) :
    ((shortAxis (cell H i hw X κ)).card:ℝ) ≤ 2*J H i := by
  have hb : shortAxis (cell H i hw X κ) ⊆ range (2*J H i) :=
    fun j hj => mem_range.mpr (axis hj).span.2.2
  exact_mod_cast (card_le_card hb).trans (le_of_eq (card_range _))
theorem q_count (Q : Finset ℕ) (d : ℕ) : ((band Q d).card:ℝ) ≤ 2*(Qs d).n := by
  have hb : band Q d ⊆ range (2*(Qs d).n) := by
    intro q hq
    obtain ⟨_,rfl⟩ := mem_filter.mp hq
    rw [mem_range,mul_comm]
    exact (pow_succ 2 (Nat.log 2 q)) ▸ Nat.lt_pow_succ_log_self (by decide : 1 < 2) q
  exact_mod_cast (card_le_card hb).trans (le_of_eq (card_range _))
theorem key_count (hw : 0 < W) (κ : Key) (hq : ∀ q ∈ Q, 1 < q) (R : ℕ) :
    let h := cover H i hw X κ hq d
    (((records h R).image Rec.key).card:ℝ) ≤
      400*rate H i d*(N H i).n*(K H i).n := by
  intro h
  have he := card_le_card (outer (h:=h) R).incl
  change _ ≤ (_ ×ˢ (N H i).span ×ˢ (K H i).span).card at he
  rw [card_product,card_product] at he
  apply (Nat.cast_le.mpr he).trans
  push_cast
  apply (mul_le_mul (r_count (H:=H) (X:=X) (i:=i) (d:=d) hw κ hq R)
    (mul_le_mul (show ((N H i).span.card:ℝ) ≤ 5*(N H i).n by exact_mod_cast span_card _)
      (show ((K H i).span.card:ℝ) ≤ 5*(K H i).n by exact_mod_cast span_card _)
      (by positivity) (by positivity)) (by positivity) (mul_nonneg (by norm_num) (rpos ..))).trans
  exact le_of_eq (by ring)

end MX50
