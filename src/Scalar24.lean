import Point24
open Finset
open MeasureTheory Real FourierTransform
open scoped FourierTransform ContDiff
noncomputable section
namespace MX19
set_option autoImplicit false
set_option maxHeartbeats 2200000
open MX18
open Filter
open MX
open scoped Classical
namespace Estimate

variable {q P x X L : ℕ} {G W : ℝ} {f : NewLevel q}
def pointCap (X L : ℕ) (G W : ℝ) :=
  (G + (W*G)*(∑' c, invsq c) + (2*L:ℝ)*(tauMax X:ℝ)^2*W*G) / floorT
def move (X P : ℕ) := 1 + Real.sqrt X/P

theorem pointCap_nn (X L : ℕ) (hg : 0 ≤ G) (hw : 0 ≤ W) :
    0 ≤ pointCap X L G W := by
  have := floorT_pos
  have hi : 0 ≤ ∑' c, invsq c := tsum_nonneg fun c => by unfold invsq; positivity
  unfold pointCap
  positivity

theorem move_ge (X P : ℕ) : 1 ≤ move X P := le_add_of_nonneg_right (by positivity)

theorem point_sum (h : Primary f G W) (hx : 0 < x) (hx' : x ≤ X)
    (hp : 0 < P) (hq : P ∣ q) (hpx : P.Coprime x) (hl : X^2 < 2^L) :
    f.pointPrice x ≤ pointCap X L G W * move X P := by
  have hw := h.w
  have hg := h.g
  let t := fun c => term q x c (logKernel f.T)
  let A := W * tauMax X * Real.sqrt X * G
  have ha : 0 ≤ A := by unfold A; positivity
  have ih : ∀ c, 0 ≤ invsq c := fun c => by unfold invsq; positivity
  obtain ⟨hs,he⟩ := regroup f.mg q x
  have ht : (∑' c, ‖t c‖) ≤ L * (2*(x.divisors.card:ℝ)/P)*A + W*G*(∑' c, invsq c) := by
    apply hs.norm.tsum_le_of_sum_le
    intro S
    let E := S.filter (fun c => 0 < c ∧ c ≤ X^2 ∧ q ∣ c)
    have hv : (∑ c ∈ S, ‖t c‖) ≤ (∑ c ∈ E, (c.gcd x:ℝ)/c*A) +
        ∑ c ∈ S, W*G*invsq c := by
      unfold E
      rw [sum_filter,← sum_add_distrib]
      apply sum_le_sum
      intro c _
      have hi := ih c
      split
      · rename_i hh
        exact (near_term h hx hx' hh.1 hh.2.1 hh.2.2).trans (le_add_of_nonneg_right (by positivity))
      · rename_i hn
        rw [zero_add]
        by_cases hh : 0 < c ∧ q ∣ c
        · exact far_term h hx hx' hh.1 (le_of_not_ge (fun h' => hn ⟨hh.1,h',hh.2⟩)) hh.2
        · rw [show t c = 0 from off _ _ _ _ hh,norm_zero]; positivity
    apply hv.trans
    rw [← sum_mul,← mul_sum]
    exact add_le_add (mul_le_mul_of_nonneg_right (gcd_sum E hp hx hpx fun c hc =>
      let h₀ := (mem_filter.mp hc).2
      ⟨h₀.1,h₀.2.1.trans_lt hl,hq.trans h₀.2.2⟩) ha)
      (mul_le_mul_of_nonneg_left (invsq_summable.sum_le_tsum S (fun _ _ => ih _)) (by positivity))
  have hv : (x.divisors.card:ℝ) ≤ tauMax X := by
    have hX : 1 ≤ X := hx.trans_le hx'
    have hi : x ∈ range (X^4+1) :=
      mem_range.mpr (Nat.lt_succ_of_le (hx'.trans (by simpa using Nat.pow_le_pow_right hX (by decide : 1 ≤ 4))))
    exact_mod_cast (le_sup (f:=fun n : ℕ => n.divisors.card) hi).trans (Nat.le_add_left _ 1)
  rw [NewLevel.pointPrice,realEntry,he,pointCap,div_mul_eq_mul_div,move]
  apply div_le_div_of_nonneg_right _ floorT_pos.le
  apply (add_le_add h.diag ((Complex.re_le_norm _).trans ((norm_tsum_le_tsum_norm hs.norm).trans ht))).trans
  have hi : 0 ≤ ∑' c, invsq c := tsum_nonneg ih
  apply le_trans (b:=G+(L * (2*(tauMax X:ℝ)/P)*A + W*G*(∑' c, invsq c)))
  · gcongr
  · unfold A
    have ht' : 0 ≤ (G+W*G*(∑' c, invsq c))*(Real.sqrt X/P) := by positivity
    have ha' : 0 ≤ (2*L:ℝ)*(tauMax X:ℝ)^2*W*G := by positivity
    simp only [div_eq_mul_inv] at ht' ⊢
    linarith only [ht',ha']

end Estimate
end MX19
