import Split78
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

def bound (r p : ℕ) := ∀ l ∈ r.primeFactors, p ≤ l
theorem least (hp : p.Prime) (hr : 0<r) :
    (p*r).minFac = p ↔ bound r p := by
  have hf : p ∣ p*r := dvd_mul_right _ _
  have hn := Nat.mul_pos hp.pos hr
  have hh : p*r ≠ 1 := ne_of_gt (hp.one_lt.trans_le (Nat.le_of_dvd hn hf))
  constructor
  · intro h l hl
    rw [←h]
    exact Nat.minFac_le_of_dvd (Nat.prime_of_mem_primeFactors hl).two_le
      (dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hl) _)
  intro h
  apply le_antisymm (Nat.minFac_le_of_dvd hp.two_le hf)
  have hm := Nat.minFac_prime hh
  rcases hm.dvd_mul.mp (Nat.minFac_dvd _) with ha|hb
  · exact ((Nat.prime_dvd_prime_iff_eq hm hp).mp ha).symm.le
  exact h _ (Nat.mem_primeFactors.mpr ⟨hm,hb,hr.ne'⟩)

def primes (H X : ℕ) :=
  (Icc (y0 H+1) ⌊cut H⌋₊).filter fun p => p.Prime ∧ p.Coprime X

theorem prime_test (hp : 0<p) :
    p ∈ primes H X ↔ y0 H < p ∧ (p:ℝ) ≤ cut H ∧ p.Prime ∧ p.Coprime X := by
  rw [primes,mem_filter,mem_Icc,Nat.le_floor_iff (by unfold cut;positivity),and_assoc]
  rfl

def accept (H X p r : ℕ) := p ∈ primes H X ∧ bound r p ∧ r.Coprime X

theorem accept_iff (hp : p.Prime) (hr : 0<r) :
    accept H X p r ↔ (p*r).minFac = p ∧ slice H X (p*r) = 1 := by
  rw [accept,prime_test hp.pos]
  by_cases ht : (p*r).minFac = p
  · have h := (least hp hr).mp ht
    simp [slice,ht,h,Nat.coprime_mul_iff_left,hp]
    tauto
  simp [ht,mt (least hp hr).mpr ht]

theorem extraction (hv : 1<v) (hs : slice H X v = 1) :
    accept H X v.minFac (v/v.minFac) := by
  have hp := Nat.minFac_prime hv.ne'
  have hr := Nat.div_pos (Nat.minFac_le (show 0<v by omega)) hp.pos
  rw [accept_iff hp hr,Nat.mul_div_cancel' (Nat.minFac_dvd v)]
  exact ⟨rfl,hs⟩
end MX78
