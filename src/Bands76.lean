import Budget76
open Finset Filter
noncomputable section
namespace MX76
open MX MX19 MX19.Estimate MX19.Estimate.Spec
open MX72 (centralTags keep)
open MX75 (mass)
open Real
open scoped FourierTransform Classical ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 20000
variable {H d X M N l u R Z r W k t Y v n m p q : ℕ} {P Q : Finset ℕ} {B : ℝ}

open MX72 (carrier pass)
variable {S : Finset Four} {x : Four}

open MX73 (once goodV)
open MX75 (chosen)
open MX72 (switched)
variable {y z w a b i j : ℕ}

open MX48 (moduli bands band)

theorem band_box (h : q ∈ band (moduli H X B) d) :
    q ∈ Icc (2^d) (2*2^d) ∧ X.Coprime q ∧ cubeless q ∧ Thin H B q := by
  obtain ⟨hh,rfl⟩ := mem_filter.mp h
  have hq := MX48.moduli_gt H X B q hh
  obtain ⟨_,he,hx,hc⟩ := mem_filter.mp hh
  have hu := Nat.lt_pow_succ_log_self (by decide : 1 < 2) q
  rw [pow_succ'] at hu
  exact ⟨mem_Icc.mpr ⟨Nat.pow_log_le_self 2 (by omega),hu.le⟩,hx,hc,he⟩

theorem window (h : MX53.Room H) (hd : d ∈ bands (moduli H X B)) :
    exp (logScale H/2 - |B| * log (logScale H) - 1) ≤ (↑(2^d:ℕ):ℝ) ∧
    (↑(2*2^d:ℕ):ℝ) ≤ exp (logScale H/2 + |B| * log (logScale H) + 1) := by
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hd
  have hh := band_box (mem_filter.mpr ⟨hq,rfl⟩ :
    q ∈ band (moduli H X B) (Nat.log 2 q))
  obtain ⟨hl,hu⟩ := mem_Icc.mp hh.1
  have he := abs_le.mp (hh.2.2.2.trans
    (mul_le_mul_of_nonneg_right (le_abs_self B) (log_nonneg h.oneL)))
  have hp : (0:ℝ)<q := by exact_mod_cast (show 0<q by have:=MX48.moduli_gt H X B q hq;omega)
  have hx : (q:ℝ) ≤ 2 * (↑(2^(Nat.log 2 q):ℕ):ℝ) := by exact_mod_cast hu
  have hv : (↑(2*2^(Nat.log 2 q):ℕ):ℝ) ≤ 2*(q:ℝ) := by exact_mod_cast Nat.mul_le_mul_left 2 hl
  constructor
  · have hm := log_le_log hp hx
    rw [log_mul (by norm_num) (by positivity)] at hm
    apply (exp_le_exp.mpr (by linarith [log_two_lt_d9] :
      logScale H/2 - |B| * log (logScale H) - 1 ≤ log (↑(2^(Nat.log 2 q):ℕ):ℝ))).trans
    exact (exp_log (by positivity)).le
  · apply hv.trans
    rw [←log_le_iff_le_exp (by positivity),log_mul (by norm_num) hp.ne']
    linarith [log_two_lt_d9]

end MX76
