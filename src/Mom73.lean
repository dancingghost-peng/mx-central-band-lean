import Euler72
open Finset Filter
noncomputable section
namespace MX73
open MX MX19 MX19.Estimate 
open MX48 (moduli bands band oriented Perm undo preserve invert tile low cut rough)
open MX55 (active55 tileSum highTile activeTags size routeB routeT routeW sorted55 perm55)
open MX71 (fits hasSingle)
open scoped FourierTransform Classical
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
variable {H d X q n k j c t : ℕ} {e : MX48.Ax} {x : Four}

open MX72 (keep D centralTags pack okP err)
open MX53 (Room tau tn)
open Real
variable {P V Q : Finset ℕ} {v w : ℕ} {B : ℝ}

open MX53 (moment_step submult)

theorem third (H : ℕ) : ∑ w ∈ Icc 1 H, tau w ^ 3 / (w:ℝ) ≤ (1+log H)^8 := by
  have ha := harmonic_le_one_add_log H
  simp only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] at ha
  have h₁ := moment_step H (fun _ => 1) (fun _ => 1) (fun _ => zero_le_one)
    (fun _ => zero_le_one) (by intros;simp)
  simp only [mul_one,one_div] at h₁
  have h₂ := moment_step H tau tau tn tn (fun _ _ => submult)
  have h₃ := h₁.trans (pow_le_pow_left₀ (sum_nonneg (fun _ _ => by positivity)) ha 2)
  have h₄ := h₂.trans (pow_le_pow_left₀ (sum_nonneg (fun _ _ =>
    div_nonneg (tn _) (by positivity))) h₃ 2)
  have h₅ := moment_step H (fun n => tau n*tau n) (fun n => tau n*tau n)
    (fun _ => mul_self_nonneg _) (fun _ => mul_self_nonneg _) (by
      intro a b x y
      rw [←sq,show tau a*tau a*(tau b*tau b)=(tau a*tau b)^2 by ring]
      exact pow_le_pow_left₀ (tn _) (submult x y) _)
  have h₆ := h₅.trans (pow_le_pow_left₀ (sum_nonneg fun _ _ =>
    div_nonneg (mul_self_nonneg _) (Nat.cast_nonneg _)) h₄ 2)
  rw [show (1+log H)^8=(((1+log H)^2)^2)^2 by ring]
  apply le_trans _ h₆
  apply sum_le_sum
  intro n _
  apply le_of_eq;ring

theorem tau_one (hw : 0 < w) : 1 ≤ tau w := by
  have h : 1 ∈ w.divisors := Nat.mem_divisors.mpr ⟨one_dvd _,hw.ne'⟩
  unfold tau
  exact_mod_cast (show 1 ≤ w.divisors.card from card_pos.mpr ⟨1,h⟩)

theorem inverse (hw : 0 < w) : 1/(w.totient:ℝ) ≤ tau w/w := by
  have hf := Nat.totient_pos.mpr hw
  have he : w ≤ w.divisors.card*w.totient := by
    calc
      _ = ∑ d ∈ w.divisors, d.totient := (Nat.sum_totient _).symm
      _ ≤ ∑ _ ∈ w.divisors, w.totient := sum_le_sum fun d hd =>
        Nat.le_of_dvd hf (Nat.totient_dvd_of_dvd (Nat.dvd_of_mem_divisors hd))
      _ = _ := by rw [sum_const,smul_eq_mul]
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,tau]
  exact_mod_cast he
end MX73
