import Money82
import SliceData82
import Jet82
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

def supportedDiv (X : ℕ) (Y : ℝ) :=
  (Icc 1 ⌊2*Y⌋₊).filter fun m => ∃ j : ℕ, m ∣ X^j
theorem div_ok (X : ℕ) (Y : ℝ) :
    ∀ m ∈ supportedDiv X Y, 0<m ∧ ∃ j : ℕ, m ∣ X^j := by
  intro m hm
  obtain ⟨h₁,h₂⟩ := mem_filter.mp hm
  exact ⟨(mem_Icc.mp h₁).1,h₂⟩

def loss (e C₀ : ℝ) (X : ℕ) (C D Y R S₀ : ℝ) :=
  C₀*((X:ℝ)*C*D*Y*R*S₀)^e

/-- Explicit external theorem input. The two smooth factors are fixed to bump.
    The exponent and constant are for the squared version. -/
def ABL (e C₀ : ℝ) : Prop :=
  ∀ (X : ℕ) (C D Y R S₀ : ℝ) (sg : Bool) (K : Finset Key) (F : Key → ℂ),
    0<X → 1≤C → 1≤D → 1≤Y → 1≤R → 1≤S₀ →
    PaperSupport X R S₀ Y sg K →
    ‖five X (1,D,C) K F‖^2 ≤ loss e C₀ X C D Y R S₀ *
      abCost X C D Y R S₀ (supportedDiv X Y) K F

def C82 (z : Block) := mainScale z.2.2 z.1
def D82 (z : Block) := mainScale z.2.1 z.1
def Y82 (N : ℕ) (U : ℝ) := (N:ℝ)^4 * stretch N U
theorem convert_five (X : ℕ) (z : Block) (K : Finset Key) (F : Key → ℂ) :
    five X (1,D82 z,C82 z) K F = five X z K F := by
  simp only [five,inner82,smooth,C82,D82,mainScale,Nat.cast_one,div_one]

variable {e C₀ : ℝ}
def inputFee (e C₀ : ℝ) (X N : ℕ) (U : ℝ) (z : Block) (j : Index) :=
  loss e C₀ X (C82 z) (D82 z) (Y82 N U) (rate N j.2.1) (rate N j.2.2) *
    raw X N (C82 z) (D82 z) (Y82 N U) (rate N j.2.1) (rate N j.2.2) U
      (supportedDiv X (Y82 N U))

theorem invoke (hA : ABL e C₀) (hc : 0≤C₀) (h : Stage H B) (hm : margin H B)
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
    (pay_AB hp hq (zero_le_one.trans hy) (zero_le_one.trans hr) (zero_le_one.trans ht)
      (rated W hi K _ hg) X (fun m h => (hg m h).1)) (by unfold loss;positivity)

end MX82

