import Bin48
import Sampling48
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
theorem plan_bin48 (L : Foundations43) (A : Arithmetic47) (R : References42)
    (mother q₀ : Test) (D₀ : ℝ) (hD : 1 ≤ D₀) (f : Profile I) (a : Bands23) :
    ∀ᶠ H : ℕ in atTop, ∀ {Q : Finset ℕ} (i : ℕ) {W : ℕ} (hw : 0 < W)
    (k : Key) (hq' : ∀ q ∈ Q, 1 < q) (d : ℕ) (_hd : 4 ≤ (Qs d).n)
    {b : Strip23} (t : Track23 b) {G : Finset (ℤ × ℤ)} (_bin : t.Bin G)
    {S : Finset ℕ} (w : Windows (b:=b) S)
    (_shape : t.a = profiles H i b.X d t.a.u b.v b.r)
    (D : ℕ) (_hr : (radius H i d D:ℤ)<b.r ∨ b.r < -(radius H i d D:ℤ))
    (_hi : ∀ d ∈ b.D, b.sgn*(b.X*d:ℕ) = t.signIndex d)
    (n m : ℕ) (_hj : ∀ i ∉ sides S, 2*(2:ℝ)^n ≤ |(i:ℝ)|)
    (z q : ℝ) (_hq : 0 ≤ q)
    (_ds : ∀ j ∈ Finset.range (n+1), ∀ neg : Bool,
      Data H (t.chart a w j neg) a.band.dual mother q₀ D₀ z)
    (_sp : ∀ j ∈ Finset.range (n+1), ∀ neg : Bool,
      Samples H (t.chart a w j neg) f q),
    ‖t.actualBin G (cover H i hw b.X k hq' d) (radius H i d D) (N H i).span (N H i).val‖ ≤ t.remainder n m +
      (‖total (b:=b) (fun d k => t.coeff d k 0)‖ +
      ((n:ℝ)+1)*(24*q*(H:ℝ)^(z-1/125))) := by
  filter_upwards [actual_bin48 L A R mother q₀ D₀ hD f a] with H estimate
  intro Q i W hw k hq' d hd b t G u S w shape D hr hi n m hj z q hq ds sp
  have sm : Sampling23 t.a (cover H i hw b.X k hq' d) (N H i).span (N H i).val := by
    rw [shape]
    exact sampling _ _ _ _ _ _ hd _ _ _
  have hp : Smooth (cover H i hw b.X k hq' d) t.a.p := by
    rw [shape]
    exact smooth _
  exact estimate t u w sm hp hr hi n m hj z q hq ds sp
end MX48
