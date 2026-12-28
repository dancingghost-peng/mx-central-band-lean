import CRT79
import Slope79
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

def unit (d m : ℕ) : ℝ := if m.Coprime d then 1 else 0
def rho (X p q m : ℕ) := residue X q (m*p)
def mixed (X p q d m : ℕ) := rho X p q m * unit d m
def diffU (d m : ℕ) := unit d m - (d.totient:ℝ)/d
def pre (t : ℕ) (f : ℕ → ℝ) := ∑ m ∈ Icc 1 t, f m
def mark (q d p r : ℕ) : ℝ := if (r:ZMod (q.gcd d)) = p then 1 else 0
def joint (X q d p r m : ℕ) : ℝ := if simultaneous X p r q d m then 1 else 0
def pulse (X q d p r m : ℕ) :=
  joint X q d p r m - mark q d p r / (q.lcm d:ℝ)
def loss (X q d p r m : ℕ) :=
  testPair X m q d p r - localMean q d p r - pulse X q d p r m
def weight (H M : ℕ) (f : ℕ → ℝ) :=
  ∑ m ∈ Icc 1 (pad M), curve H M m * f m

theorem table (hd : 0<d) (m : ℕ) :
    unit d m = ∑ a ∈ d.divisors, if a ∣ m then (moebius a:ℝ) else 0 := by
  have h := congrArg Complex.re (MX19.sieve23 hd m)
  simpa only [Complex.re_sum,apply_ite Complex.re,Complex.intCast_re,
    Complex.zero_re,Complex.one_re,unit] using h.symm

theorem multiples (ha : 0<a) (t : ℕ) (f : ℕ → ℝ) :
    (∑ m ∈ (Icc 1 t).filter (fun m => a ∣ m), f m) =
      ∑ i ∈ Icc 1 (t/a), f (a*i) := by
  symm
  apply sum_bij' (fun i _ => a*i) (fun m _ => m/a)
  · intro i hi
    obtain ⟨hl,hu⟩ := mem_Icc.mp hi
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos ha hl,
      (Nat.mul_le_mul_left a hu).trans (Nat.mul_div_le _ _)⟩,dvd_mul_right ..⟩
  · intro m hm
    obtain ⟨hi,hd⟩ := mem_filter.mp hm
    obtain ⟨hl,hu⟩ := mem_Icc.mp hi
    exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hl hd) ha,Nat.div_le_div_right hu⟩
  · intro i hi
    exact Nat.mul_div_cancel_left i ha
  · intro m hm
    exact Nat.mul_div_cancel' (mem_filter.mp hm).2
  · intros;rfl

theorem mob (hd : 0<d) (t : ℕ) (f : ℕ → ℝ) :
    (∑ m ∈ Icc 1 t, f m * unit d m) =
      ∑ a ∈ d.divisors, (moebius a:ℝ) * ∑ i ∈ Icc 1 (t/a), f (a*i) := by
  simp only [table hd,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro a ha
  rw [←mul_sum,←multiples (Nat.pos_of_mem_divisors ha),sum_filter,mul_sum]
  exact sum_congr rfl (fun m _ => by split <;> ring)

end MX80

