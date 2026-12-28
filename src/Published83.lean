import Ratio82
open Finset Filter
noncomputable section
namespace MX83
open MX Real MX79
open MX80 MX81 MX82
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
variable {K : Finset Key} {F : Key → ℂ} {J : Finset ℕ}
variable {C D Y R S₀ e C₀ : ℝ}

/-- Assing, Blomer and Li, Theorem 2.3. Only the length next to RS
    is divided by m. The additive term aSNR uses the full length. -/
def part83 (X : ℕ) (C D Y R S₀ : ℝ) (m : ℕ) :=
  C*S₀*(R*S₀ + Y/m)*(C+R*D)+X*S₀*Y*R

def published (X : ℕ) (C D Y R S₀ : ℝ) (J : Finset ℕ) (K : Finset Key) (F : Key → ℂ) :=
  (X:ℝ)^MX82.theta * (∑ m ∈ J, (m:ℝ)^MX82.theta *
    part83 X C D Y R S₀ m * restricted K F m) + tailFee C D Y R S₀ * l2 K F

/-- External analytic input with q=1 and the actual two fixed bumps. -/
def ABL83 (e C₀ : ℝ) : Prop :=
  ∀ (X : ℕ) (C D Y R S₀ : ℝ) (sg : Bool) (K : Finset Key) (F : Key → ℂ),
    0<X → 1≤C → 1≤D → 1≤Y → 1≤R → 1≤S₀ →
    PaperSupport X R S₀ Y sg K →
    ‖five X (1,D,C) K F‖^2 ≤ MX82.loss e C₀ X C D Y R S₀ *
      published X C D Y R S₀ (supportedDiv X Y) K F

theorem correction83 (X m : ℕ) (C D Y R S₀ : ℝ) :
    part83 X C D Y R S₀ m - shiftFee X C D (Y/m) R S₀ =
      X*S₀*(Y-Y/m)*R := by
  unfold part83 shiftFee
  ring

theorem pay_published (hc : 0≤C) (hd : 0≤D) (hy : 0≤Y) (hr : 0≤R) (hs : 0≤S₀)
    (h : Rated N U J K F) (X : ℕ) (hj : ∀ m ∈ J, 0<m) :
    published X C D Y R S₀ J K F ≤ MX82.raw X N C D Y R S₀ U J := by
  unfold published MX82.raw
  rw [add_mul]
  apply add_le_add _ (mul_le_mul_of_nonneg_left h.1 (by unfold tailFee; positivity))
  rw [mul_assoc,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply le_trans _ (mul_le_mul_of_nonneg_left h.2 (by unfold shiftFee; positivity))
  rw [mul_sum]
  apply sum_le_sum
  intro m hm
  have he : Y/m ≤ Y := div_le_self hy (by exact_mod_cast hj m hm)
  rw [mul_comm ((m:ℝ)^MX82.theta),mul_assoc]
  have hl : 0 ≤ restricted K F m := by unfold restricted;positivity
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  unfold part83 shiftFee;gcongr

theorem invoke83 (hA : ABL83 e C₀) (hc : 0≤C₀) (h : Stage H B) (hm : margin H B)
    {z : Block} (hz : z∈inputs H B) (hx : 0<X) (hn : 2≤N) (hu : 0≤U)
    (W : Trip → ℂ) (hi : Invoice X N b z.1 S U (coeff82 W))
    (K : Finset Key) (j : Index)
    (hs : PaperSupport X (rate N j.2.1) (rate N j.2.2) (Y82 N U) j.1 K) :
    ‖five X z K (weights X N b z.1 S U W)‖^2 ≤ inputFee e C₀ X N U z j := by
  obtain ⟨hd,_,hf,_⟩ := scales_final h hm hz
  have hr := (rate_range hn j.2.1).1
  have ht := (rate_range hn j.2.2).1
  have hy : 1 ≤ Y82 N U := one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (by exact_mod_cast show 1≤N by omega)) (stretch_one N hu)
  have hh := hA X (C82 z) (D82 z) _ _ _ _ K (weights X N b z.1 S U W)
    hx hf hd hy hr ht hs
  rw [convert_five] at hh
  apply hh.trans
  have hp : 0 ≤ C82 z := zero_le_one.trans hf
  have hq : 0 ≤ D82 z := zero_le_one.trans hd
  have hg := div_ok X (Y82 N U)
  exact mul_le_mul_of_nonneg_left
    (pay_published hp hq (zero_le_one.trans hy) (zero_le_one.trans hr) (zero_le_one.trans ht)
      (rated W hi K _ hg) X (fun m h => (hg m h).1)) (by unfold MX82.loss;positivity)


end MX83

