import Shell
open Finset MeasureTheory
noncomputable section
namespace MX18
set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace Scale
variable (b : Scale)
def tax (A : ℝ) (j : ℕ) := 4*A/((2:ℝ)^j)^6

theorem fees (j c : ℕ) {A : ℝ} (ha : 0 ≤ A)
    (hc : (c:ℝ) < 2*2^j*b.R) :
    0 ≤ b.limit A j ∧ b.limit A j * c ≤ tax A j*b.Y^2 ∧
    b.limit A j * (⌊b.radius j⌋:ℤ)^2 ≤ tax A j * (b.r:ℝ)^2 * (b.R/b.Y) * b.Y := by
  have hr := b.hr
  have hy := b.hy
  have hR := b.hR
  have hp : 1 ≤ (2:ℝ)^j := one_le_pow₀ (by norm_num)
  have hm : 0 ≤ b.limit A j := by unfold limit; positivity
  refine ⟨hm,?_,?_⟩
  · apply (mul_le_mul_of_nonneg_left hc.le hm).trans
    unfold limit tax
    field_simp
    nlinarith
  · have hf : 0 ≤ (⌊b.radius j⌋:ℤ) := Int.floor_nonneg.mpr (by unfold radius; positivity)
    apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (by exact_mod_cast hf) (Int.floor_le (b.radius j)) 2) hm).trans
    unfold limit tax radius
    exact le_of_eq (by field_simp; ring)

theorem tau_bound {N : ℕ} (hN : 2*(b.r:ℝ)*b.R/b.Y ≤ N)
    (j : ℕ) (m : ℤ) (hm : |m| ≤ ⌊b.radius j⌋^2) :
    m.natAbs.divisors.card ≤ tauMax N * (2^j)^4 := by
  have hr := b.hr
  have hy := b.hy
  have hR := b.hR
  apply tau_shell (one_le_pow₀ (by decide : 1 ≤ (2:ℕ)))
  have hh : b.radius j ≤ ((2:ℝ)^j * N) := by
    unfold radius
    exact (le_of_eq (by ring : 2 * (2:ℝ)^j * b.r * b.R / b.Y =
      2^j * (2*(b.r:ℝ)*b.R/b.Y))).trans (mul_le_mul_of_nonneg_left hN (by positivity))
  have hh' : ⌊b.radius j⌋ ≤ ((2:ℤ)^j * N) := by
    exact_mod_cast (Int.floor_le (b.radius j)).trans hh
  have hf : 0 ≤ (⌊b.radius j⌋:ℤ) := Int.floor_nonneg.mpr (by unfold radius; positivity)
  have h := hm.trans (pow_le_pow_left₀ hf hh' 2)
  rw [← Int.natCast_natAbs] at h
  exact_mod_cast h

def fee (A : ℝ) (N : ℕ) := 8*tauMax N * A * (b.Y^2 + 2*b.r*b.R)

theorem per_modulus {K : ℝ → ℂ} {C : ℝ} (h : BK K C) (p q : Test)
    {P d e c N : ℕ} {a : ℤ} (hp : 1 < P) (hc : 0 < c) (hcP : P ∣ c)
    (h1 : P.Coprime b.r) (h2 : P.Coprime d) (h3 : P.Coprime e)
    (hN : 2*(b.r:ℝ)*b.R/b.Y ≤ N)
    (j : ℕ) (F : Finset Point)
    (hs : ∀ l ∈ F, Lift b.r c d e a l ∧ b.bin c l = j) :
    ∑ l ∈ F, ‖b.term K p q c l‖ ≤
    ((c.gcd d:ℝ)/c) * (b.fee (testCost p q C) N / ((2:ℝ)^j)^2) := by
  have ha := cost_pos p q C
  have hR := b.hR
  have hy := b.hy
  rcases F.eq_empty_or_nonempty with he|⟨l,hl⟩
  · rw [he,sum_empty]; unfold fee; positivity
  obtain ⟨h0,hc',ht⟩ := b.fees j c ha (b.limits (hs l hl).2).1
  have hf := packet (r:=(b.r:ℤ)) (c:=(c:ℤ)) (P:=(P:ℤ)) (a:=a)
      (d:=(d:ℤ)) (e:=(e:ℤ)) (D:=tauMax N * (2^j)^4) (T:=⌊b.radius j⌋)
      (G:=tax (testCost p q C) j) (Z:=b.R/b.Y) (Y:=b.Y) (S:=F)
      (by exact_mod_cast hp) (by exact_mod_cast hcP) h1.isCoprime
      h2.isCoprime h3.isCoprime (by exact_mod_cast b.hr) (by exact_mod_cast hc)
      (fun v hv => ⟨(hs v hv).1,(b.limits (hs v hv).2).2⟩)
      (fun m _ hm => b.tau_bound hN j m hm) h0 (by simpa using hc')
      (by simpa using ht) (fun v => ‖b.term K p q c v‖) (fun v hv => b.entry h p q hc (hs v hv).2)
  apply hf.trans
  apply le_of_eq
  simp only [Int.gcd,Int.natAbs_natCast,Int.cast_natCast,fee,tax]
  push_cast
  field_simp
  ring
end Scale
end MX18
