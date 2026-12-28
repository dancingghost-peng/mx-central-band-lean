import Euler82
import Actual82
import Tau82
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

def divisorMajor (ρ C : ℝ) (X : ℕ) (Y : ℝ) := ((2*Y)^ρ * (C*(X:ℝ)^ρ))^2

theorem small_divisors {ρ : ℝ} (hr : 0<ρ) :
    ∃ C : ℝ, 1≤C ∧ ∀ (X : ℕ) (Y : ℝ), 0<X → 1≤Y →
      ∑ m ∈ supportedDiv X Y, tau m ≤ divisorMajor ρ C X Y := by
  obtain ⟨C,hc,he⟩ := euler_control hr
  refine ⟨C,hc,fun X Y hx hy => ?_⟩
  exact (divisor_charge X Y).trans (pow_le_pow_left₀ (Nat.cast_nonneg _)
    ((size_rank hx hr hy).trans (mul_le_mul_of_nonneg_left (he X hx) (by positivity))) 2)

def finalBill (e C₀ ρ C : ℝ) (H X N : ℕ) (B U : ℝ) (z : Block) (j : Index) :=
  (36 * gross H N B U)^2 *
    (loss e C₀ X (C82 z) (D82 z) (Y82 N U) (rate N j.2.1) (rate N j.2.2) *
     (mix X N (top H B) (stretch N U) (divisorMajor ρ C X (Y82 N U))*weightCost N U))

theorem end82 (B : ℝ) (sw : SW) (hk : 24≤k) {e C₀ ρ : ℝ}
    (hA : ABL e C₀) (hc : 0≤C₀) (hr : 0<ρ) :
    ∃ C : ℝ, 1≤C ∧
    ∀ᶠ H : ℕ in atTop, ∀ {X t : ℕ} {Q : Finset ℕ},
      H ≤ X → X < 2*H → Q ⊆ MX48.moduli H X B → t ≤ H/2 →
      2 * (H/logScale H^(9/4:ℝ)) < drift H X t Q →
      ∃ M N b f z j, Chart H X t M N b Q f ∧ z ∈ inputs H B ∧
        target H N ^ 2 < finalBill e C₀ ρ C H X N B (spanHz H N B k) z j := by
  obtain ⟨C,hC,hs⟩ := small_divisors hr
  refine ⟨C,hC,?_⟩
  filter_upwards [numeric82 B sw hk hA hc,stages B,margin_large B] with H he h hm
  intro X t Q hx hu hq ht hd
  obtain ⟨M,N,b,f,z,j,w,hz,hb⟩ := he hx hu hq ht hd
  have hp : 0<X := by have := h.room.big;omega
  have hn := chart_two h w
  have hv := (span_pos h w.pos k).le
  have hy : 1≤Y82 N (spanHz H N B k) := one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (by exact_mod_cast w.pos)) (stretch_one N hv)
  obtain ⟨hd',_,hc',_⟩ := scales_final h hm hz
  have h₁ := (rate_range hn j.2.1).1
  have h₂ := (rate_range hn j.2.2).1
  have h₃ : 1 ≤ C82 z := hc'
  have h₄ : 1 ≤ D82 z := hd'
  refine ⟨M,N,b,f,z,j,w,hz,hb.trans_le ?_⟩
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (mix_bound h hm hu hn hv hz j _ (hs X _ hp hy))
      (by unfold loss;positivity)) (sq_nonneg _)

end MX82

