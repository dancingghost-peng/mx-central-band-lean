import Tail89
open Finset Filter Real
noncomputable section
namespace MX89
open MX MX19 MX48 MX53
open scoped Classical Topology
set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 16000
variable {H X q t l n d m p v i j r k N : ℕ} {Q S : Finset ℕ} {B Z : ℝ}

def P (H : ℕ) := ⌊(H:ℝ)^(501/1000:ℝ)⌋₊
def gain (H : ℕ) := (H:ℝ)^(995/1000:ℝ)
structure Range (H : ℕ) (B : ℝ) : Prop where
  a : Scale H
  s : MX49.Small H B

variable (h : Range H B)
include h
theorem hOne : 1 ≤ (H:ℝ) := by
  have := h.s.big
  exact_mod_cast (show 1≤H by omega)

theorem pLower : 2 ≤ P H := by
  apply Nat.le_floor
  rw [Nat.cast_ofNat]
  have h₁ := hOne h
  have h₂ : (4:ℝ) ≤ H := by exact_mod_cast h.s.big
  calc
    (2:ℝ) = (4:ℝ)^(1/2:ℝ) := by rw [←sqrt_eq_rpow,show (4:ℝ)=(2:ℝ)^2 by norm_num,Real.sqrt_sq (by norm_num : (0:ℝ)≤2)]
    _ ≤ (H:ℝ)^(1/2:ℝ) := rpow_le_rpow (by norm_num) h₂ (by norm_num)
    _ ≤ _ := rpow_le_rpow_of_exponent_le h₁ (by norm_num)

theorem supportedQ (hq : Q ⊆ moduli H X B) : Q ⊆ Icc 2 (P H) := by
  intro q hq'
  obtain ⟨h₁,hh,_⟩ := mem_filter.mp (hq hq')
  have h₂ := (mem_Icc.mp h₁).1
  refine mem_Icc.mpr ⟨h₂,Nat.le_floor ?_⟩
  have hp := h.s.big
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_rpow (by positivity)]
  have hl := (abs_le.mp hh).2
  have h₃ := h.s.thin
  have h₄ := h.s.tiny
  have he : logScale H = log 2 + log H := log_mul (by norm_num) (by positivity)
  unfold MX49.ε at h₃ h₄
  linarith [h.a.room.one]

theorem lengths (hd : d ∈ Icc 1 (D0 H)) :
    P H ≤ H/d ∧ d ≤ H ∧ (d:ℝ) ≤ (H:ℝ)^(1/100:ℝ) := by
  obtain ⟨hp,hu⟩ := mem_Icc.mp hd
  rw [d_eq h.a] at hu
  have he := (Nat.cast_le (α:=ℝ)).mpr hu |>.trans (Nat.floor_le (by positivity))
  have h₁ := hOne h
  have h₂ : (d:ℝ) ≤ H := he.trans (rpow_le_self_of_one_le h₁ (by norm_num))
  refine ⟨(Nat.le_div_iff_mul_le hp).mpr ?_,Nat.cast_le.mp h₂,he⟩
  have hl := Nat.floor_le (by positivity : 0 ≤ (H:ℝ)^(501/1000:ℝ))
  have hc := mul_le_mul hl he (Nat.cast_nonneg _) (by positivity)
  rw [←rpow_add (by linarith : (0:ℝ)<H)] at hc
  exact_mod_cast hc.trans (rpow_le_self_of_one_le h₁ (by norm_num))

theorem shrink :
    gain H * logScale H^4 ≤ MX89.fee H := by
  have hl := h.a.room.pos
  have hp : 0 < (H:ℝ) := by linarith [hOne h]
  have hh := h.s.loss
  unfold MX49.ε at hh
  rw [fee,le_div_iff₀ (by positivity),mul_assoc,←pow_add,gain]
  apply (log_le_log_iff (by positivity) hp).mp
  rw [log_mul (by positivity) (by positivity),log_rpow hp,log_pow];push_cast
  linarith [h.a.room.one,log_nonneg h.a.room.oneL]

theorem pair_exp (hd : d ∈ Icc 1 (D0 H)) :
    (P H:ℝ)*((H:ℝ)^(1/3:ℝ)*(H:ℝ)^(1/1000:ℝ))*d ≤ gain H := by
  have h₁ := hOne h
  have hp : 0<(H:ℝ) := by linarith
  have hl : (P H:ℝ) ≤ (H:ℝ)^(501/1000:ℝ) := Nat.floor_le (by positivity)
  refine (mul_le_mul (mul_le_mul_of_nonneg_right hl (by positivity))
    (lengths h hd).2.2 (by positivity) (by positivity)).trans ?_
  rw [←rpow_add hp,←rpow_add hp,←rpow_add hp]
  exact rpow_le_rpow_of_exponent_le h₁ (by norm_num)

theorem triple_exp (hd : d ∈ Icc 1 (D0 H)) :
    ((H/d:ℕ):ℝ)^(40/51+1/1000:ℝ)*(P H:ℝ)^(7/17:ℝ)*d ≤ gain H := by
  let b : ℝ := 40/51+1/1000
  have h₁ := hOne h
  have hp : 0<(H:ℝ) := by linarith
  have hl : (P H:ℝ) ≤ (H:ℝ)^(501/1000:ℝ) := Nat.floor_le (by positivity)
  have hd' : 0<d := (mem_Icc.mp hd).1
  have e : (d:ℝ) = (d:ℝ)^b * (d:ℝ)^(1-b) := by
    rw [←rpow_add (by positivity),add_sub_cancel,rpow_one]
  have he : ((H/d:ℕ):ℝ) * d ≤ H := by exact_mod_cast Nat.div_mul_le_self H d
  calc
    _ = (((H/d:ℕ):ℝ) * d)^b * (P H:ℝ)^(7/17:ℝ)*(d:ℝ)^(1-b) := by
      rw [Real.mul_rpow (by positivity) (by positivity)]
      change ((H/d:ℕ):ℝ)^b * _ * _ = _
      calc
        _ = ((H/d:ℕ):ℝ)^b * (P H:ℝ)^(7/17:ℝ) * ((d:ℝ)^b*(d:ℝ)^(1-b)) :=
          congrArg (fun x => ((H/d:ℕ):ℝ)^b * (P H:ℝ)^(7/17:ℝ) * x) e
        _ = _ := by ring
    _ ≤ (H:ℝ)^b * ((H:ℝ)^(501/1000:ℝ))^(7/17:ℝ) *
          ((H:ℝ)^(1/100:ℝ))^(1-b) := by
      have hh := (lengths h hd).2.2
      have hb : 0 ≤ b := by norm_num [b]
      have hb' : 0 ≤ 1-b := by norm_num [b]
      gcongr
    _ ≤ _ := by
      rw [←Real.rpow_mul hp.le,←Real.rpow_mul hp.le,←rpow_add hp,←rpow_add hp]
      exact rpow_le_rpow_of_exponent_le h₁ (by norm_num [b])
end MX89
