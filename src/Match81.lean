import Global81
import Pay81
open Finset Filter
noncomputable section
namespace MX81
open MX Real MX79
open MX80
open scoped FourierTransform ComplexConjugate
open MX53 (tau tn)
open MX76 (Env slack76 environs)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
variable {H X M N m n p q r g t a b k s w v l u i j d : ℕ}
variable {P Q S : Finset ℕ} {G A B U : ℝ} {c f : ℕ → ℝ}

def kSpin (X q d : ℕ) (a : Key) : ℂ :=
  if valid q d a then (𝐞 ((X:ℝ)*a.2.2 * Nat.gcdA (a.2.1*left q d) (a.1*right q d) /
    ((a.1:ℝ)*right q d)):ℂ) else 0

theorem recover_spin (X q d : ℕ) (z : Duo) :
    kSpin X q d (rank (q.gcd d) (q.gcd d) z) =
    if valid q d (rank (q.gcd d) (q.gcd d) z) then spin X q d z.1 z.2 else 0 := by
  rw [rank_down]
  simp only [kSpin,spin,jointInv,rank,Nat.cast_mul]
  rfl

def keyTotal (D : Finset Duo) (X q d : ℕ) (W : Duo → ℂ) : ℂ :=
  ∑ a ∈ D.image (rank (q.gcd d) (q.gcd d)),
    push (q.gcd d) (q.gcd d) D W a * kSpin X q d a

def commonD (X N b g : ℕ) (S : Finset ℕ) (U : ℝ) := other X N b g g S U

theorem match_raw (T : MX18.Test) (X N b : ℕ) (hq : 0<q) (hd : 0<d)
    (S : Finset ℕ) (U : ℝ) :
    active T X N b q d S U =
      (keyTotal (commonD X N b (q.gcd d) S U) X q d (priceW T X q d)).re := by
  rw [active,common_support hq hd,sum_filter,keyTotal,←regroup,Complex.re_sum,commonD]
  apply sum_congr rfl
  intro z _
  rw [recover_spin]
  split
  · rfl
  · rw [mul_zero,Complex.zero_re]

theorem match_scaled (T : MX18.Test) (X b : ℕ) (hq : 0<q) (hd : 0<d)
    (S : Finset ℕ) (U : ℝ) (h : Stage H B) (hn : 0<N) :
    active T X N b q d S U = unitCost H N B ^2 *
      (keyTotal (commonD X N b (q.gcd d) S U) X q d (actualW T H X N q d B)).re := by
  have hp : (unitCost H N B:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (paid_pos h hn).ne'
  have aux (u : ℝ) (v : ℂ) : u * v.re = ((u:ℂ)*v).re := by simp [Complex.mul_re]
  rw [match_raw T X N b hq hd,aux]
  apply congrArg Complex.re
  rw [keyTotal,keyTotal,←regroup,←regroup,Complex.ofReal_pow,mul_sum]
  apply sum_congr rfl
  intro z _
  rw [actualW,←mul_assoc,mul_div_cancel₀ _ (pow_ne_zero 2 hp)]

end MX81

