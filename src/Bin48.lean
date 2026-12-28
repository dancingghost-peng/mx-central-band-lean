import Block48
import Table23
open Finset
noncomputable section
namespace MX48
open MX MX19
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

open Filter MX18 MX19.Estimate MX19.Estimate.Spec
open Bands23 Track23
variable {I : Type} [NormedAddCommGroup I] [NormedSpace ℝ I]
set_option maxRecDepth 18000 in
theorem actual_bin48 (L : Foundations43) (A : Arithmetic47) (R : References42)
    (mother q₀ : Test) (D₀ : ℝ) (hD : 1 ≤ D₀) (f : Profile I) (a : Bands23) :
    ∀ᶠ H : ℕ in atTop, ∀ {C : Finset Four} {Q : Finset ℕ}
    {b : Strip23} (t : Track23 b) {G : Finset (ℤ × ℤ)} (_bin : t.Bin G)
    {S : Finset ℕ} (w : Windows (b:=b) S)
    {h : Cover C Q} {N : Finset ℕ} {W : ℕ → ℝ}
    (_sm : Sampling23 t.a h N W) (_hp : Smooth h t.a.p)
    {ρ : ℕ} (_hr : (ρ:ℤ)<b.r ∨ b.r < -(ρ:ℤ))
    (_hi : ∀ d ∈ b.D, b.sgn*(b.X*d:ℕ) = t.signIndex d)
    (n m : ℕ) (_hj : ∀ i ∉ sides S, 2*(2:ℝ)^n ≤ |(i:ℝ)|)
    (z q : ℝ) (_hq : 0 ≤ q)
    (_ds : ∀ j ∈ Finset.range (n+1), ∀ neg : Bool,
      Data H (t.chart a w j neg) a.band.dual mother q₀ D₀ z)
    (_sp : ∀ j ∈ Finset.range (n+1), ∀ neg : Bool,
      Samples H (t.chart a w j neg) f q),
    ‖t.actualBin G h ρ N W‖ ≤ t.remainder n m +
      (‖total (b:=b) (fun d k => t.coeff d k 0)‖ +
      ((n:ℝ)+1)*(24*q*(H:ℝ)^(z-1/125))) := by
  filter_upwards [block48 L A R mother a.band.dual q₀ D₀ hD f] with H ht
  intro C Q b t G u S w h N W sm hp ρ hr hi n m hj z q hq ds sp
  rw [u.reindex]
  have hc := t.conversion a w sm hp hr hi n 224 m hj
  refine (norm_le_norm_sub_add _ _).trans (add_le_add hc ?_)
  apply (norm_add_le _ _).trans
  apply add_le_add le_rfl
  apply (norm_sum_le _ _).trans
  apply le_trans (b:=∑ _j ∈ Finset.range (n+1), 24*q*(H:ℝ)^(z-1/125))
  · apply sum_le_sum
    intro j hj'
    apply (norm_add_le _ _).trans
    rw [norm_star]
    have he (neg : Bool) : ‖expand (t.chart a w j neg) 224‖ ≤
        12*q*(H:ℝ)^(z-1/125) := by
      rw [show expand (t.chart a w j neg) 224 = (t.chart a w j neg).block from
        ((t.chart a w j neg).block_to_seven 224).symm]
      exact ht _ z q (ds _ hj' neg) (sp _ hj' neg) hq
    exact (add_le_add (he false) (he true)).trans (le_of_eq (by ring))
  rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
end MX48
