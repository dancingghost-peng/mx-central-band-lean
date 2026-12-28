import Pole80
open Finset Filter
noncomputable section
namespace MX80
open MX Real MX79
open ArithmeticFunction
open MX53 (tau tn)
open MX76 (U Env slack76 environs)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
variable {H X M N m n p q r g t a b l u i j d : ℕ}
variable {P Q S : Finset ℕ} {G A B : ℝ} {c f : ℕ → ℝ}

open MX19 (freqTerm progression)
def dual (T : MX18.Test) (l z : ℕ) (i : ℤ) :=
  freqTerm T l z i - (l:ℂ)⁻¹*freqTerm T 1 0 i

theorem dual_zero (T : MX18.Test) (l z : ℕ) : dual T l z 0 = 0 := by
  simp [dual,freqTerm]

theorem dual_sum (T : MX18.Test) (hl : 0<l) (z : ℕ) : Summable (dual T l z) :=
  ((progression T (show (0:ℝ)<l by positivity) z).1).sub
    ((progression T (by norm_num : (0:ℝ)<1) 0).1.mul_left (l:ℂ)⁻¹)

theorem dual_line (H : ℕ) (hm : 0<M) (hl : 0<l) (z : ℕ) :
    (↑(line H M l z - (l:ℝ)⁻¹*line H M 1 0):ℂ) =
    ∑' i : ℤ, dual (MX79.test H M hm) l z i := by
  have hi := line_poisson H hm (by decide : 0<1) 0
  rw [Nat.cast_one,Nat.cast_zero] at hi
  have hs := (progression (MX79.test H M hm) (show (0:ℝ)<l by positivity) z).1
  have ht := (progression (MX79.test H M hm) (by norm_num : (0:ℝ)<1) 0).1
  simp only [Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_inv,
    Complex.ofReal_natCast,line_poisson H hm hl,hi,dual,hs.tsum_sub (ht.mul_left (l:ℂ)⁻¹),
    tsum_mul_left]

def exactFreq (T : MX18.Test) (X q d p r : ℕ) :=
  mark q d p r * (∑' i : ℤ, dual T (q.lcm d) (pole X q d p r) i).re

theorem freq_identity (hq : 0<q) (hd : 0<d) (hx : X.Coprime q) (hy : X.Coprime d)
    (hp : p.Coprime q) (hr : r.Coprime d) (H : ℕ) (hm : 0<M) :
    weight H M (pulse X q d p r) = exactFreq (MX79.test H M hm) X q d p r := by
  rw [pulse_line hq hd hx hy hp hr,exactFreq,←dual_line H hm (Nat.lcm_pos hq hd)]
  rfl

end MX80

