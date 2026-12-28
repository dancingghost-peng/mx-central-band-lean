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

open MX48 (moduli bands band Qs Ax tile low oriented Perm cut rough)
open MX77 (m0 n0 breadth)
open MX55 (active55 sorted55 perm55)
variable {e : Ax} {a₀ y₀ : Four}

theorem whole_prime (h : Stage H B) (ha : a₀ ∈ tile H e) (ht : a₀.prod ≤ H)
    (hu : MX48.slope a₀ a₀.u ≤ 9/50)
    (hj : Rough (cut H) j) (hj' : j < 2*(low e).u) : j.Prime := by
  obtain ⟨h₁,h₂⟩ := MX77.large ha
  have hp : 1 < a₀.prod := by rw [MX77.prod_eq];exact one_lt_mul_of_lt_of_le h₁ h₂.le
  have hh : (1:ℝ) < a₀.prod := by exact_mod_cast hp
  have hb := log_pos hh
  have hw := log_le_log (by positivity) (by exact_mod_cast ht : (a₀.prod:ℝ)≤H)
  have hg := h.small.tiny
  have hH := h.small.bigR
  unfold MX49.ε at hg
  obtain ⟨⟨h₃,_⟩,_⟩ := MX19.tile_mem.mp ha
  have h₄ : (low e).u ≤ a₀.u := (mem_Ico.mp (mem_filter.mp h₃).1).1
  have h₅ := (mem_filter.mp h₃).2.1
  have hm : 0<j := Nat.zero_lt_one.trans hj.1
  have h₆ : (j:ℝ) < 2*a₀.u := by exact_mod_cast hj'.trans_le (Nat.mul_le_mul_left _ h₄)
  have hx := log_lt_log (by positivity) h₆
  rw [log_mul (by norm_num) (by positivity)] at hx
  rw [MX48.slope,div_le_iff₀ hb] at hu
  have hlow : (j:ℝ) < cut H ^2 := by
    rw [cut,←log_lt_log_iff (by positivity) (by positivity),log_pow,log_rpow (zero_lt_one.trans hH)]
    push_cast
    linarith [h.room.one]
  by_contra hnp
  have hi := hj.2 j.minFac (Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime (by have := hj.1;omega),
    Nat.minFac_dvd _,hm.ne'⟩)
  have hv := hlow.trans_le (pow_le_pow_left₀ (by unfold cut;positivity) hi.le 2)
  exact (not_lt_of_ge (Nat.minFac_sq_le_self hm hnp)) (by exact_mod_cast hv)

end MX83

