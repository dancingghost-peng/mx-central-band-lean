import Dual80
import Tails23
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

open MX19 (freqTerm high_single highFee high_cut zz)
def hz (A : ℝ) := Icc (-⌊A⌋) ⌊A⌋
def liveHz (A : ℝ) := (hz A).erase 0
def Z := ∑' i : ℤ, zz i

theorem Zpos : 0 ≤ Z := tsum_nonneg fun _ => by unfold zz; positivity
theorem mem_hz (A : ℝ) (k : ℤ) : k ∈ hz A ↔ |(k:ℝ)| ≤ A := by
  rw [hz,mem_Icc,←abs_le,←Int.cast_abs,Int.le_floor]
theorem mem_live (A : ℝ) (k : ℤ) : k ∈ liveHz A ↔ k ≠ 0 ∧ |(k:ℝ)| ≤ A := by
  rw [liveHz,mem_erase,mem_hz]

theorem osc_tail (T : MX18.Test) (hl : 0<l) (z : ℕ) (ha : 0<A)
    (m : ℕ) (S : Finset ℤ) (hs : ∀ i ∉ S, A ≤ |(i:ℝ)|) :
    ‖(∑' i : ℤ, freqTerm T l z i) - ∑ i ∈ S, freqTerm T l z i‖ ≤
      highFee T l A m * Z := by
  have hn : 0 ≤ highFee T l A m := by
    have := MX19.derivMass_nonneg T (m+2)
    unfold highFee;positivity
  apply (high_cut S hn _).2
  intro i hi
  rw [freqTerm,norm_mul,Circle.norm_coe,mul_one]
  exact high_single T (by positivity : (0:ℝ)<l) ha m (hs i hi)

theorem integer_tail (T : MX18.Test) (m : ℕ) :
    ‖(∑' i : ℤ, freqTerm T 1 0 i) - freqTerm T 1 0 0‖ ≤ highFee T 1 1 m * Z := by
  have h := osc_tail T (by decide : 0<(1:ℕ)) 0 (by norm_num : (0:ℝ)<1) m {0} (by
    intro i hi
    rw [mem_singleton] at hi
    rw [←Int.cast_abs]
    exact_mod_cast (show (1:ℤ) ≤ |i| by have := abs_pos.mpr hi;omega))
  simpa using h

theorem osc_zero (T : MX18.Test) (l z : ℕ) :
    freqTerm T l z 0 = (l:ℂ)⁻¹*freqTerm T 1 0 0 := sub_eq_zero.mp (dual_zero T l z)
theorem finite_split (T : MX18.Test) (l z : ℕ) (ha : 0<A) :
    ∑ i ∈ hz A, freqTerm T l z i =
      (∑ i ∈ liveHz A, freqTerm T l z i) + (l:ℂ)⁻¹*freqTerm T 1 0 0 := by
  rw [←osc_zero T l z,liveHz,sum_erase_add _ _ ((mem_hz A 0).mpr (by simpa using ha.le))]

end MX80

