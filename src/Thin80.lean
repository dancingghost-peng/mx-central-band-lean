import Core80
import Drift49
open Finset Filter
noncomputable section
namespace MX80
open MX Real MX79
open ArithmeticFunction
open MX53 (tau tn)
open MX76 (U Env slack76 environs)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
variable {H X M N m n p q r g t a b l u i j d : ℕ}
variable {P Q S : Finset ℕ} {G A B : ℝ} {c f : ℕ → ℝ}

theorem moduli_card (s : MX49.Small H B) (hs : Q ⊆ MX48.moduli H X B) :
    (Q.card:ℝ) ≤ (H:ℝ)^(3/5:ℝ) := by
  have hH := s.bigR
  have hh : Q ⊆ Icc 1 ⌊(H:ℝ)^(3/5:ℝ)⌋₊ := by
    intro q hq
    have hl := MX48.moduli_gt H X B q (hs hq)
    have hu := (mem_filter.mp (hs hq)).2.1
    have ho : 0 < (q:ℝ) := by positivity
    refine mem_Icc.mpr ⟨hl.le,Nat.le_floor ?_⟩
    rw [←Real.log_le_log_iff ho (by positivity),Real.log_rpow (by positivity)]
    rw [Thin,abs_le] at hu
    have he := s.thin
    have ht := s.tiny
    unfold MX49.ε at he ht
    have ht' : logScale H = Real.log 2 + Real.log H :=
      Real.log_mul (by norm_num) (by positivity)
    linarith [hu.2,Real.log_pos hH]
  have ha := card_le_card hh
  rw [Nat.card_Icc,Nat.add_sub_cancel] at ha
  exact (Nat.cast_le.mpr ha).trans (Nat.floor_le (by positivity))

theorem room_cost (hr : MX53.Room H) (hx : H ≤ X) (hu : X < 2*H)
    (hn : (N:ℝ) ≤ MX48.cut H) :
    (2*(N:ℝ))^2 * (15*(H:ℝ)^(3/5:ℝ)*ell X^16) ≤
      (H:ℝ)*N / logScale H^(312:ℝ) := by
  have ho : 1 ≤ (H:ℝ) := by exact_mod_cast (show 1≤H by have := hr.big;omega)
  have xp : 0<X := by have := hr.big;omega
  have hl := hr.pos
  have he : ell X ≤ logScale H^2 := by
    apply le_trans _ hr.scale
    exact add_le_add le_rfl (log_le_log (by positivity)
      (by exact_mod_cast (show X≤25*H by omega)))
  have ht : 60 * ell X^16 * logScale H^(312:ℝ) ≤ MX50.T H := by
    have hf : (60:ℝ) ≤ logScale H := by linarith [hr.large]
    apply le_trans _ hr.drift
    rw [show (312:ℝ) = ↑(312:ℕ) by norm_num,Real.rpow_natCast]
    have hu' := pow_le_pow_left₀ ((show (0:ℝ) ≤ 1 by norm_num).trans (ell_one X)) he 16
    apply (mul_le_mul_of_nonneg_right (mul_le_mul hf hu' (by positivity) hl.le)
      (by positivity : 0 ≤ logScale H^312)).trans
    rw [←pow_mul,←pow_succ',←pow_add]
    exact pow_le_pow_right₀ hr.oneL (by decide)
  have hh : (N:ℝ) * (H:ℝ)^(3/5:ℝ) * (60 * ell X^16 * logScale H^(312:ℝ)) ≤ H := by
    apply (mul_le_mul (mul_le_mul_of_nonneg_right hn
      (by positivity : 0 ≤ (H:ℝ)^(3/5:ℝ))) ht (by positivity) (by unfold MX48.cut;positivity)).trans
    unfold MX48.cut MX50.T
    rw [←Real.rpow_add (by positivity),←Real.rpow_add (by positivity)]
    exact (Real.rpow_le_rpow_of_exponent_le ho (by norm_num : (13:ℝ)/100+3/5+1/10000 ≤ 1)).trans_eq
      (Real.rpow_one _)
  rw [le_div_iff₀ (by positivity)]
  convert mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg (α:=ℝ) N) using 1
  ring

end MX80

