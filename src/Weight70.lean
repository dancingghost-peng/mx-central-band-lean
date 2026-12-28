import Diag70
open Finset Filter
noncomputable section
namespace MX70
open MX MX66 MX66G MX66J
open MX48 (Qs)
open scoped FourierTransform Classical
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
variable {H d X q n k j c L : ℕ} {s : MX66.Scene} {r : ℤ}

variable {i : Shape} {m : ℕ}

def atom (i : Shape) (_d X : ℕ) (h : ℤ) (q y : ℕ) :=
  MX19.freqTerm i.m.test q (MX19.root X q y) h

def linPiece (i : Shape) (d X : ℕ) (h : ℤ) (n m c q : ℕ) :=
  if q.Coprime X ∧ n.Coprime q ∧ m.Coprime q then
    ((Qs d).val q:ℂ)*atom i d X h q (n%q) * (1/((c*q).totient:ℂ)) else 0

/-- q where c divides q must not be dropped. Both rows use the same physical
    phase, even when the coprimality mask changes. -/
theorem split_weight (hc : c.Prime) (i : Shape) (d X n m q : ℕ) (h : ℤ) :
    linPiece i d X h n m c q =
      (c:ℂ)⁻¹ * MX54.row (Qs d) i.m (m*X) n X h q +
      (c:ℂ)⁻¹ * ((c-1:ℕ):ℂ)⁻¹ * MX54.row (Qs d) i.m (m*X*c) n X h q := by
  have cp := hc.pos
  have cn : (c:ℂ) ≠ 0 := by exact_mod_cast cp.ne'
  have cm : (((c-1:ℕ):ℂ)) ≠ 0 := by exact_mod_cast (show c-1 ≠ 0 by have := hc.one_lt;omega)
  have em : ((c-1:ℕ):ℂ) = c-1 := Nat.cast_sub cp |>.trans (by simp)
  simp only [linPiece,atom,MX54.row,Nat.coprime_mul_iff_left,
    Nat.coprime_comm (n:=q) (m:=X)]
  by_cases good : n.Coprime q ∧ m.Coprime q ∧ X.Coprime q
  · have hg : X.Coprime q ∧ n.Coprime q ∧ m.Coprime q := ⟨good.2.2,good.1,good.2.1⟩
    rw [if_pos good,if_pos hg]
    by_cases hcq : c ∣ q
    · have ne : ¬ c.Coprime q := fun h => (hc.coprime_iff_not_dvd.mp h) hcq
      simp only [Nat.totient_mul_of_prime_of_dvd hc hcq,Nat.cast_mul,ne,and_false,if_false,
        mul_zero,add_zero,mul_inv_rev,one_div]
      ring
    have cop := hc.coprime_iff_not_dvd.mpr hcq
    rw [if_pos (show n.Coprime q ∧ (m.Coprime q ∧ X.Coprime q) ∧ c.Coprime q from
      ⟨good.1,good.2,cop⟩),Nat.totient_mul_of_prime_of_not_dvd hc hcq,Nat.cast_mul]
    simp only [one_div,mul_inv_rev]
    have e : (c:ℂ)⁻¹ + (c:ℂ)⁻¹ * ((c-1:ℕ):ℂ)⁻¹ = ((c-1:ℕ):ℂ)⁻¹ := by
      field_simp [cn,cm]
      rw [em]
      ring
    linear_combination -(((Qs d).val q:ℂ)*MX19.freqTerm i.m.test q
      (MX19.root X q (n%q)) h * (q.totient:ℂ)⁻¹)*e
  split_ifs <;> first | (exfalso;tauto) | ring
end MX70
