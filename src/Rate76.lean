import Test76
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

variable {x₁ x₂ α β γ δ ε : ℝ}

def slack76 : ℝ := 1/10000000
structure U (H : ℕ) (x α β : ℝ) : Prop where
  space : MX53.Room H
  nn : 0 ≤ x
  le : x ≤ (H:ℝ)^α * logScale H^β

theorem U.hp (a : U H x₁ α β) : 0 < (H:ℝ) := by
  exact_mod_cast (show 0<H by have:=a.space.big;omega)

theorem U.mul (a : U H x₁ α β) (b : U H x₂ γ δ) :
    U H (x₁*x₂) (α+γ) (β+δ) := by
  have hp := a.hp
  have hl := a.space.pos
  refine ⟨a.space,mul_nonneg a.nn b.nn,?_⟩
  rw [Real.rpow_add hp,Real.rpow_add hl,mul_mul_mul_comm]
  exact mul_le_mul a.le b.le b.nn (by positivity)

theorem U.pow (a : U H x₁ α β) (e : ℝ) (he : 0 ≤ e) :
    U H (x₁^e) (α*e) (β*e) := by
  refine ⟨a.space,Real.rpow_nonneg a.nn _,?_⟩
  rw [Real.rpow_mul a.hp.le,Real.rpow_mul a.space.pos.le,
    ←Real.mul_rpow (Real.rpow_nonneg a.hp.le _) (Real.rpow_nonneg a.space.pos.le _)]
  exact Real.rpow_le_rpow a.nn a.le he

theorem U.npow (a : U H x₁ α β) (n : ℕ) :
    U H (x₁^n) (α*n) (β*n) := by
  simpa only [Real.rpow_natCast_mul,Real.rpow_natCast] using a.pow n (Nat.cast_nonneg n)

theorem U.relax (a : U H x₁ α β) (h : α = γ) (he : β ≤ δ) : U H x₁ γ δ := by
  subst γ
  exact ⟨a.space,a.nn,a.le.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le a.space.oneL he) (Real.rpow_nonneg a.hp.le _))⟩

theorem U.down (a : U H x₁ α β) (hn : 0 ≤ x₂) (he : x₂ ≤ x₁) : U H x₂ α β :=
  ⟨a.space,hn,he.trans a.le⟩

theorem U.div (a : U H x₁ α β) (hb : logScale H^δ ≤ x₂) :
    U H (x₁/x₂) α (β-δ) := by
  have hl := a.space.pos
  have hp := a.hp
  have h₂ := (Real.rpow_pos_of_pos hl δ).trans_le hb
  refine ⟨a.space,div_nonneg a.nn h₂.le,?_⟩
  rw [Real.rpow_sub hl,←mul_div_assoc]
  exact (div_le_div_of_nonneg_right a.le h₂.le).trans (div_le_div_of_nonneg_left (by positivity) (by positivity) hb)

theorem U.add (a : U H x₁ α β) (b : U H x₂ γ δ)
    (h : 2 ≤ logScale H^slack76) (he : γ = α) (hl : β ≤ ε) (hr : δ ≤ ε) :
    U H (x₁+x₂) α (ε+slack76) := by
  have hp := a.hp
  have hn := a.space.pos
  refine ⟨a.space,add_nonneg a.nn b.nn,?_⟩
  rw [Real.rpow_add hn,←mul_assoc]
  apply le_trans _ (mul_le_mul_of_nonneg_left h (by positivity))
  rw [mul_two]
  exact add_le_add (a.relax rfl hl).le (b.relax he hr).le

theorem sizeU (h : MX53.Room H) (n : ℕ) : U H (MX55.size H n) 1 (0-n) := by
  have hu : U H (H:ℝ) 1 0 := ⟨h,by positivity,by simp⟩
  exact hu.div (by rw [Real.rpow_natCast])

end MX76
