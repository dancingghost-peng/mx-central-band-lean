import Size83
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
variable {x y z a₁ a₂ a₃ d₁ d₂ C C₀ ρ : ℝ}

def shortMix (X N : ℕ) (P T J : ℝ) :=
  (X:ℝ)^MX82.theta*(38*P^2*(N:ℝ)^6*T)*J +
    (8*P^3*(N:ℝ)^3*T + 2*P^2*(N:ℝ)^4*T)

theorem mix_eq (X N : ℕ) (P T J : ℝ) :
    mix X N P T J = shortMix X N P T J * (N:ℝ)^2 := by
  unfold mix shortMix
  ring

def front (H N : ℕ) (B U : ℝ) :=
  (36*16:ℝ)^2*1024*logScale H^7264 * V H B^20 * stretch N U^7 * (1+stretch N U)

theorem peel (a c y d : ℝ) (hn : 0<N) :
    a / (d*(N:ℝ)^2) * c * (y*(N:ℝ)^2) = a*c*y / d := by
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,←mul_assoc, mul_div_mul_right _ _ (by positivity : (N:ℝ)^2 ≠ 0)]

theorem cancel_ratio (hn : 0<N) (X H : ℕ) (B e C₀ ρ C U : ℝ) (z : Block) (j : Index) :
    ratio82 e C₀ ρ C H X N B U z j =
      front H N B U *
      MX82.loss e C₀ X (C82 z) (D82 z) (Y82 N U) (rate N j.2.1) (rate N j.2.2) *
      shortMix X N (MX82.top H B) (stretch N U) (divisorMajor ρ C X (Y82 N U)) / (H:ℝ)^2 := by
  rw [ratio82,normalizedFee,mix_eq,peel _ _ _ _ hn]
  rfl

end MX83

