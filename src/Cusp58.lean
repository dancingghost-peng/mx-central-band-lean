import Level58
open Finset Filter
noncomputable section
namespace MX58
open MX MX18 MX19 MX19.Estimate MX19.Estimate.Spec MX19.Family
open scoped FourierTransform ContDiff Classical
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 14000
open Real

variable {q R P A b M k s N Y B W : ℕ} {D : Finset ℕ} {Z : ℝ}

open FourierTransform

/-- Signed first column. c already includes W and the inverse is modulo c. -/
def kreis (B c : ℕ) (sg : ℤ) (m n : ℕ) : ℂ :=
  MX19.signedKl (sg*m*Nat.gcdA B c) n c

def turn (W B l : ℕ) : ℂ := (𝐞 ((l:ℝ)*invK B W/B):ℂ)
theorem turn_unit (W B l : ℕ) : ‖turn W B l‖ = 1 := Circle.norm_coe _
def phaseColumn (W B : ℕ) (u : ℕ → ℂ) (l : ℕ) := turn W B l*u l
theorem phase_energy (S : Finset ℕ) (u : ℕ → ℂ) :
    energy S (phaseColumn W B u) = energy S u := by
  simp [energy,phaseColumn,turn_unit]

/-- RHS of Drappeau Lemma 4.3 at trivial multiplier, with no squarefree condition on B. -/
def atCusp (W B c : ℕ) (sg : ℤ) (m n : ℕ) :=
  turn W B n * kreis B c sg m n

def geom (W B : ℕ) (sg : ℤ) (moduli : Finset ℕ) (g : ℕ → ℂ) (m n : ℕ) :=
  ∑ c ∈ moduli, if W ∣ c ∧ c.Coprime B then kreis B c sg m n / (c:ℂ)*g c else 0

def wide (W B : ℕ) (sg : ℤ) (moduli : Finset ℕ) (g : ℕ → ℂ) (m n : ℕ) :=
  ∑ c ∈ moduli, if W ∣ c ∧ c.Coprime B then
    atCusp W B c sg m n / ((c:ℂ)*Real.sqrt B)*g c else 0

theorem cusp_transfer (hb : 0 < B) (sg : ℤ) (D S E : Finset ℕ) (v u g : ℕ → ℂ) :
    contract D S A v u (geom W B sg E g) =
      (Real.sqrt B:ℂ)*contract D S A v (phaseColumn W B u) (wide W B sg E g) := by
  have hp : (Real.sqrt B:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  unfold contract
  simp only [mul_sum,geom,wide]
  apply sum_congr rfl
  intro d _
  apply sum_congr rfl
  intro l _
  have ht : turn W B l * star (turn W B l) = 1 := by
    rw [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,turn_unit]
    norm_num
  apply sum_congr rfl
  intro c _
  split
  · simp only [atCusp,phaseColumn,star_mul',div_eq_mul_inv,mul_inv_rev]
    calc
      _ = (v d * star (u l) * (kreis B c sg (A*d) l * (c:ℂ)⁻¹*g c)) *
          (turn W B l * star (turn W B l)) * ((Real.sqrt B:ℂ)*(Real.sqrt B:ℂ)⁻¹) := by
            rw [ht,mul_inv_cancel₀ hp,mul_one,mul_one]
      _ = _ := by ring
  · simp

/-- Width from N=B W and the particular cusp 1/W. -/
theorem mu_cusp (l : Level N B W P A) :
    (Nat.gcd W (N/W):ℝ)/N = 1/(N:ℝ) := by rw [l.cusp,Nat.cast_one]

theorem shifts (l : Level N B W P A) (c : ℕ) (h : c.Coprime B) :
    ∃ i j : ℤ, (B:ℤ)*Nat.gcdA B c + c*i = 1 ∧
      (W:ℤ)*Nat.gcdA W B+B*j = 1 := by
  refine ⟨Nat.gcdB B c,Nat.gcdB W B,?_,?_⟩
  · rw [←Nat.gcd_eq_gcd_ab,h.symm.gcd_eq_one];norm_num
  · rw [←Nat.gcd_eq_gcd_ab,l.sep.symm.gcd_eq_one];norm_num

end MX58
