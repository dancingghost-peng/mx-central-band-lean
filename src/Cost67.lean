import Price67
import Ordinary67
open Finset Filter
noncomputable section
namespace MX67
open MX MX19 MX58 MX19.Estimate MX19.Estimate.Spec
open scoped FourierTransform Classical
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 15000
variable {p c z t B W m n : ℕ} {a b sg : ℤ}

open Real
variable {P A U N q : ℕ} {L η C V t : ℝ} {χ : ℝ → ℂ} {s : Seeds32}
variable {T : Table}

namespace Cell

theorem fee_nn (x : Cell) (P : ℕ) : 0 ≤ x.fee P := Real.sqrt_nonneg _

/-- The right length and the level grow together. The original normalisation
uses N=B*W and pays at most one additional square root of B. -/
theorem fee_full {x : Cell} (h : x.Fit A P B L η) :
    x.fee P ≤ √B * MX58.budget P (B*x.W) x.Z x.F x.D x.S x.v x.u := by
  have hw := h.toLevel.wp
  have hb := h.toLevel.bp
  have he : (1:ℝ) + x.F/x.W ≤ B*(1+x.F/((B*x.W:ℕ):ℝ)) := by
    rw [Nat.cast_mul,mul_add,mul_one]
    have : (1:ℝ) ≤ B := by exact_mod_cast hb
    field_simp
    <;> nlinarith
  unfold fee MX58.budget
  rw [← Real.sqrt_mul (by positivity),mul_left_comm (B:ℝ)]
  apply Real.sqrt_le_sqrt
  apply mul_le_mul_of_nonneg_left _ (MX58.shape_nn _ h.left.1 _ _)
  unfold MX58.shape
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_right he (MX58.energy_nn ..)

theorem realizes {x : Cell} (h : x.Fit A P B L η) {F : ℝ → ℂ}
    (a : Realizes B x.W sg F T) :
    contract x.D x.S A x.v x.u
      (geometricSide x.W (kernel x.W B sg) (fun y => F (y/√B))) = x.eval A T := by
  unfold eval contract
  apply sum_congr rfl
  intro d hd
  apply sum_congr rfl
  intro l hl
  rw [a.value (Nat.mul_pos h.ha (h.left.pos d hd)) (h.right.pos l hl)]

/-- Internal induction on the two possible auxiliary primes. -/
def Pays (T : Table) (A P U N B : ℕ) (L η C : ℝ) : Prop :=
  ∀ x : Cell, U ∣ x.W → B*x.W ∣ N → x.Fit A P B L η → ‖x.eval A T‖ ≤ C*x.fee P

theorem raise_pay (hp : p.Prime) (ha : p.Coprime A) (he : η ≤ 1)
    (sf : Squarefree N) (hc : 0 ≤ C) (h : Pays T A P U N B (p*L) η C) :
    Pays (raiseAt p T) A P U N (p*B) L η (2*√p*C) := by
  intro x hx hd hf
  have h₁ := h (x.lo p) hx ((Nat.mul_dvd_mul (dvd_mul_left B p) (dvd_refl x.W)).trans hd)
    (fit_lo hp hf)
  have h₂ := h (x.hi p) (hx.trans (dvd_mul_left ..))
    (show B*(p*x.W) ∣ N by rw [mul_left_comm,←mul_assoc];exact hd)
    (fit_hi hp he (sf.squarefree_of_dvd hd) hf)
  rw [x.fee_hi hp.pos] at h₂
  have h₃ := h₁.trans (mul_le_mul_of_nonneg_left (x.fee_lo hp.pos P hf.left.1 hf.right.1) hc)
  exact (x.cost_split hp.pos ha T).trans
    ((mul_le_mul_of_nonneg_left (add_le_add h₃ h₂) (Real.sqrt_nonneg _)).trans (le_of_eq (by ring)))

theorem pair_pay (hp : p.Prime) (hq : q.Prime) (ha : (p.lcm q).Coprime A)
    (he : η ≤ 1) (sf : Squarefree N) (hc : 0 ≤ C)
    (h : Pays T A P U N 1 ((↑(p.lcm q):ℝ)*L) η C) :
    Pays (pair p q T) A P U N (p.lcm q) L η (4*√(p.lcm q)*C) := by
  have ha' := ha.of_dvd_left (Nat.dvd_lcm_left ..)
  have ha'' := ha.of_dvd_left (Nat.dvd_lcm_right ..)
  unfold pair
  split
  next hq' =>
    subst q
    simp only [Nat.lcm_self] at h ⊢
    have eh := raise_pay hp ha' he sf hc h
    rw [mul_one] at eh
    intro x hx hd hf
    exact (eh x hx hd hf).trans (mul_le_mul_of_nonneg_right
      (by gcongr;norm_num) (x.fee_nn P))
  next hq' =>
    rw [((Nat.coprime_primes hp hq).mpr hq').lcm_eq_mul] at h ⊢
    rw [Nat.cast_mul,mul_comm (p:ℝ) (q:ℝ),mul_assoc] at h
    have eh := raise_pay hp ha' he sf (by positivity) (raise_pay hq ha'' he sf hc h)
    rw [mul_one] at eh
    rw [Nat.cast_mul,Real.sqrt_mul (by positivity),
        show 4*(√p*√q)*C = 2*√p*(2*√q*C) by ring]
    exact eh

end Cell
end MX67
