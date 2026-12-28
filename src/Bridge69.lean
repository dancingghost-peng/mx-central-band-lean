import Supply69
open Finset Filter
noncomputable section
namespace MX69
open MX MX66G MX66J
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000
open DirichletCharacter
open MX54 (Ch prim LS)

open MX66 (poly bandPrimes)
open Real
variable {H X d : ℕ} {i : Shape}

def allowance (H : ℕ) (i : Shape) (d : ℕ) :=
  16000 * MX53.B^4 * V i d / Real.log H^2798

/-- Only a one-sided upper bound on the real part of the nonzero frequencies
is needed. The prime-count hypothesis is on complete initial intervals. -/
theorem bridge69 (ls : LS) (sw : ∀ᶠ H in atTop, AP H) :
    ∀ᶠ H : ℕ in atTop, ∀ {X d : ℕ} {e : MX48.Ax} {u : Bool},
    Frame H (box e u) d → H ≤ X → X < 2*H → ∀ a a' : Four,
    ∀ (T : Finset ℕ) (b : ℕ → ℝ), (∀ m ∈ T, (box e u).m.n ≤ m ∧ m ≤ 4*(box e u).m.n) →
    ∀ {Q : Finset ℕ}, (∀ q ∈ Q, 1 < q) → (∀ q ∈ Q, X.Coprime q) →
    let i := box e u
    let C := poly H 1200
    let S := MX48.band Q d
    let F := legs H X e a a' u
    (∑ q ∈ S, |row F X q T b|)^2 ≤
      S.card * (∑ m ∈ T, b m^2) * (40*Real.log C) *
        (allowance H i d + (remainder H X d i F).re) := by
  filter_upwards [zero69 ls sw,supply69,MX66.poly_range 1200] with H h hs hl
  intro X d e u f hx hu a a' T b hT Q hq hX i C S F
  let P := (bandPrimes X C).card
  let D := dispersion H X d i F
  have hd : 0 ≤ D := sum_nonneg fun _ _ => pay_nn .. 
  have hm : 0 < Real.log H := Real.log_pos f.h
  have hz : ‖firstZero H X d i F‖ ≤ allowance H i d :=
    (le_div_iff₀ (by positivity : 0 < Real.log H^2798)).mpr
      ((mul_comm _ _).le.trans (h f hx hu a a'))
  have ht : D ≤ allowance H i d + (remainder H X d i F).re := by
    have he := congrArg Complex.re (split_table f F X)
    rw [Complex.ofReal_re,Complex.add_re] at he
    exact he.le.trans (add_le_add (Complex.re_le_norm _ |>.trans hz) le_rfl)
  obtain ⟨hp,hc⟩ := hs X hx hu
  have hp' : 0 < (P:ℝ) := Nat.cast_pos.mpr hp
  have lc : 0 ≤ Real.log C := log_nonneg (by exact_mod_cast hl.1)
  apply le_of_mul_le_mul_left _ hp'
  apply (first_table f hl.2 a a' T b hT hq hX).trans
  calc
    _ ≤ (S.card:ℝ)*(((∑ m ∈ T, b m^2)*(2*(20*Real.log C*P))) * D) := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      apply mul_le_mul_of_nonneg_right _ hd
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact mul_le_mul_of_nonneg_left hc (by norm_num)
    _ = (P:ℝ)*((S.card:ℝ)*(∑ m ∈ T, b m^2)*(40*Real.log C)*D) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht (by positivity)) hp'.le

end MX69
