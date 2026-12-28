import Sieve69
open Finset Filter
noncomputable section
namespace MX69
open MX MX48 MX66G MX66J
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000
open DirichletCharacter
open MX54 (Ch prim LS)

open Real
open MX53 (B bp)
open MX54 (totients)
variable {C : Finset UVJ} {Z v D : ℕ} {P : ℝ}
def Local (C : Finset UVJ) (v Z : ℕ) (P : ℝ) :=
  ∀ d : ℕ, 2 ≤ d → (d:ℝ) ≤ P → ∀ χ ∈ prim d, ‖value C v χ‖ ≤ Z/P

theorem local_packet (s : Local C v Z P) {d : ℕ} (hd : 2 ≤ d) (hd' : (d:ℝ) ≤ P) :
    packet C v d ≤ P*((Z:ℝ)/P)^2 := by
  have : NeZero d := ⟨by omega⟩
  have hc := Nat.totient_pos.mpr (show 0 < d by omega)
  have he : (prim d).card ≤ d.totient := by
    apply (card_le_card (filter_subset _ _)).trans
    rw [card_univ,← Nat.card_eq_fintype_card,
      DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
  unfold packet
  apply le_trans (b:= (d:ℝ)/d.totient * (d.totient*((Z:ℝ)/P)^2))
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply (sum_le_sum fun χ h => pow_le_pow_left₀ (norm_nonneg _) (s d hd hd' χ h) 2).trans
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast he) (sq_nonneg _)
  rw [← mul_assoc,div_mul_cancel₀ _ (by positivity)]
  exact mul_le_mul_of_nonneg_right hd' (sq_nonneg _)

theorem blend (ls : LS) (l : Light C Z) (s : Local C v Z P) (hp : 0 < P) (D : ℕ) :
    ∑ d ∈ Icc 2 D, packet C v d ≤
      (D:ℝ)*(D+Z/P)*(Z*B^4) := by
  have hb : 1 ≤ B^4 := one_le_pow₀ bp
  by_cases h : P ≤ (D:ℝ)
  · apply (large ls l v D).trans
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    rw [mul_add,←sq,←mul_div_assoc]
    exact add_le_add le_rfl ((le_div_iff₀ hp).mpr (by nlinarith))
  apply (sum_le_sum fun d hd => local_packet s (mem_Icc.mp hd).1
    ((Nat.cast_le.mpr (mem_Icc.mp hd).2).trans (le_of_not_ge h))).trans
  rw [sum_const,nsmul_eq_mul]
  calc
    _ ≤ (D:ℝ)*(P*((Z:ℝ)/P)^2) := by gcongr;simp [Nat.card_Icc]
    _ = (D:ℝ)*(Z/P)*(Z*(1:ℝ)) := by field_simp
    _ ≤ _ := by gcongr;exact le_add_of_nonneg_left (by positivity)


variable {Y : ℕ}
theorem average (ls : LS) (l : Light C Z) (hp : 0 < P)
    (s : ∀ v ∈ Icc 1 Y, Local C v Z P)
    {qs : Finset ℕ} (hs : ∀ q ∈ qs, 0 < q ∧ Y ≤ 10*q ∧ q ≤ Y) :
    (∑ q ∈ qs, mass C q) ≤
      (1+log Y)^2 * (10*((Y:ℝ)+Z/P)*(Z*B^4)) := by
  apply (regroup C hs).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right (totients Y) (by positivity))
  rw [sum_mul]
  apply sum_le_sum
  intro v hv
  obtain ⟨hv₁,hv₂⟩ := mem_Icc.mp hv
  have hy : 0 < Y := by omega
  have hvp := Nat.totient_pos.mpr hv₁
  have h₁ : (v:ℝ)*(↑(Y/v):ℝ) ≤ Y := by exact_mod_cast Nat.mul_div_le Y v
  have h₂ : (↑(Y/v):ℝ) ≤ Y := by exact_mod_cast Nat.div_le_self Y v
  apply (mul_le_mul_of_nonneg_left (blend ls l (s v hv) hp (Y/v)) (by positivity :
    0 ≤ 10*(v:ℝ)/(Y*v.totient))).trans
  rw [←mul_assoc,←mul_assoc _ (↑(Y/v):ℝ) (_+_)]
  calc
    _ ≤ (1/(v.totient:ℝ)*10)*(Y+Z/P)*(Z*B^4) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply mul_le_mul _ (add_le_add h₂ le_rfl) (by positivity) (by positivity)
      field_simp
      exact h₁
    _ = _ := by ring


end MX69
