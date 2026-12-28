import Group77
open Finset Filter
noncomputable section
namespace MX78
open MX MX19 MX19.Estimate MX19.Estimate.Spec
open MX48 (tile low high Ax oriented Perm moduli bands band)
open MX55 (active55 size)
open MX72 (keep Central)
open Real
open scoped FourierTransform Classical ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 20000
variable {H d X M N k j D p r t n m l u q v Y R Z w y z W : ℕ}
variable {e : Ax} {x : Four} {B : ℝ} {P Q : Finset ℕ}
open MX77 (m0 n0 J bigAt colsAt freeCost y0 d0 breadth admissible)
open MX48 (cut rough)
variable {A : Finset Four} {a b : Four}

open ArithmeticFunction
def c (Y d : ℕ) : ℝ := if d ∣ Y.factorial then (moebius d : ℝ) else 0
def delta (Y v : ℕ) : ℝ := if rough Y v then 1 else 0
theorem modest (Y d : ℕ) : |c Y d| ≤ 1 := by
  unfold c
  split
  · rw [←Int.cast_abs]
    exact_mod_cast abs_moebius_le_one (n:=d)
  simp

theorem fine (hv : 0<v) : rough Y v ↔ (Y.factorial).Coprime v := by
  constructor
  · intro h
    by_contra hn
    obtain ⟨p,hp,ha,hb⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
    have hi := h p (Nat.mem_primeFactors.mpr ⟨hp,hb,hv.ne'⟩)
    exact (not_lt_of_ge (Nat.cast_le.mpr (hp.dvd_factorial.mp ha))) hi
  intro h p hp
  obtain ⟨hp,hv',_⟩ := Nat.mem_primeFactors.mp hp
  apply Nat.cast_lt.mpr
  by_contra! he
  exact (Nat.Prime.not_coprime_iff_dvd.mpr
    ⟨p,hp,hp.dvd_factorial.mpr he,hv'⟩) h

theorem inclusion (hv : 0<v) (Y : ℕ) :
    delta Y v = ∑ d ∈ v.divisors, c Y d := by
  have h := congrArg Complex.re (MX19.sieve23 hv Y.factorial)
  rw [delta, fine hv]
  simp [apply_ite Complex.re] at h
  unfold c
  rw [h]
  congr 1
  all_goals exact Subsingleton.elim ..

def high (Y D v : ℕ) :=
  ∑ d ∈ v.divisors.filter (fun d => D<d ∧ d ∈ (Y+1).smoothNumbers), c Y d

theorem truncate (hv : 0<v) (Y D : ℕ) :
    delta Y v = MX77.polynomial (c Y) D v + high Y D v := by
  have he : (Icc 1 D).filter (fun d => d ∣ v) = v.divisors.filter (· ≤ D) := by
    ext d
    simp only [mem_filter,mem_Icc,Nat.mem_divisors]
    exact ⟨fun h => ⟨⟨h.2,hv.ne'⟩,h.1.2⟩,fun h => ⟨⟨Nat.pos_of_dvd_of_pos h.1.1 hv,h.2⟩,h.1.1⟩⟩
  rw [inclusion hv,MX77.polynomial,←sum_filter,he,
    ←sum_filter_add_sum_filter_not v.divisors (fun d => d ≤ D) (c Y)]
  congr 1
  symm
  apply sum_subset
  · intro d hd
    exact mem_filter.mpr ⟨(mem_filter.mp hd).1,not_le.mpr (mem_filter.mp hd).2.1⟩
  intro d hd h
  rw [c,if_neg]
  intro h'
  apply h
  refine mem_filter.mpr ⟨(mem_filter.mp hd).1,lt_of_not_ge (mem_filter.mp hd).2,
    Nat.mem_smoothNumbers'.mpr ?_⟩
  intro p hp hpd
  exact Nat.lt_succ_of_le (hp.dvd_factorial.mp (dvd_trans hpd h'))
end MX78
