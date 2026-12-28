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

theorem sw_compare {L : ℝ} (hl : 2 ≤ L) :
    L^4001 ≤ L^powerSW ∧ 2*(L^4001)^2 ≤ L^powerSW := by
  have h₁ : 1≤L := by linarith
  constructor
  · rw [←Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le h₁ (by norm_num [powerSW])
  apply le_trans (mul_le_mul_of_nonneg_right hl (sq_nonneg _))
  rw [←pow_mul,←pow_succ',←Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le h₁ (by norm_num [powerSW])

theorem sw69 (sw : SW) : MX69.SiegelWalfisz := by
  have ht : Tendsto (fun u : ℕ => Real.log u) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [sw,ht.eventually (eventually_ge_atTop 2)] with u h hl
  intro d hd hq
  obtain ⟨ha,hb⟩ := sw_compare hl
  obtain ⟨b,hb'⟩ := h d hd (hq.trans ha)
  refine ⟨b,fun r hr => (hb' r hr).trans ?_⟩
  exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) hb

end MX83

