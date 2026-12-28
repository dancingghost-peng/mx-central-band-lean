import Mom73
import Fiber73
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


theorem total_price (a : Room H) (hx : H ≤ X) (hu : X < 2*H)
    (ht : t ≤ H/2) (B : ℝ) (hw : w ∈ Icc 1 H) :
    table H X t B w ≤ 4*MX53.B^3 * H * tau w / w := by
  apply le_trans (b:=∑ e ∈ centralTags H B, ∑ x ∈ keep H X t e, |residue X w x.prod|)
  · exact sum_le_sum fun e _ => abs_sum_le_sum_abs .. 
  apply (carrier_le (X:=X) a ht B (fun n => |residue X w n|) (fun _ => abs_nonneg _)).trans
  have hb := MX53.bp
  have hp : 0 < w := (mem_Icc.mp hw).1
  have he : 1 ≤ (H:ℝ)/w := (one_le_div (by positivity)).mpr (by exact_mod_cast (mem_Icc.mp hw).2)
  have htau := tau_one hp
  have hf := Nat.totient_pos.mpr hp
  apply le_trans (b:=MX53.B^3 * (2*H/(w:ℝ) + 1 + H*(tau w/w)))
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply le_trans (b:=∑ n ∈ Icc 1 H,
      ((if n%w = X%w then (1:ℝ) else 0)+1/(w.totient:ℝ)))
    · apply sum_le_sum
      intro n _
      unfold residue
      apply (abs_sub ..).trans
      apply add_le_add
      · exact (abs_of_nonneg (by split <;> norm_num)).le
      split <;> simp
    rw [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel]
    exact add_le_add (hitprice hx hu w) (mul_le_mul_of_nonneg_left (inverse hp) (by positivity))
  have hh : (H:ℝ)/w ≤ H*(tau w/w) := by
    rw [←mul_div_assoc]
    exact div_le_div_of_nonneg_right (le_mul_of_one_le_right (by positivity) htau) (by positivity)
  apply le_trans (b:=MX53.B^3*(4*((H:ℝ)*(tau w/w))))
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [mul_div_assoc];linarith
  exact le_of_eq (by ring)

def cost (H : ℕ) := 4*MX53.B^3 * H * (1+log H)^8

theorem square_cost (a : Room H) (hx : H ≤ X) (hu : X < 2*H)
    (ht : t ≤ H/2) (B : ℝ) (hw : Q ⊆ Icc 1 H) :
    (∑ w ∈ Q, tau w^2 * table H X t B w) ≤ cost H := by
  have hb := MX53.bp
  apply le_trans _ (mul_le_mul_of_nonneg_left (third H) (by positivity : (0:ℝ) ≤ 4*MX53.B^3*H))
  rw [mul_sum]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg hw (fun w _ _ => by have := tn w;positivity))
  apply sum_le_sum
  intro w hm
  exact (mul_le_mul_of_nonneg_left (total_price a hx hu ht B (hw hm)) (sq_nonneg (tau w))).trans
    (le_of_eq (by ring))

theorem weighted (a : Room H) (hx : H ≤ X) (hu : X < 2*H)
    (ht : t ≤ H/2) (B : ℝ) (hw : Q ⊆ Icc 1 H) :
    (∑ w ∈ Q, tau w * table H X t B w)^2 ≤
      (∑ w ∈ Q, table H X t B w) * cost H := by
  let f := table H X t B
  have h := sum_mul_sq_le_sq_mul_sq Q (fun w => √(f w)) (fun w => tau w * √(f w))
  have hs (w : ℕ) : √(f w) ^ 2 = f w := Real.sq_sqrt (nt ..)
  have hn (w : ℕ) : √(f w) * (tau w*√(f w)) = tau w*f w := by
    rw [mul_left_comm,←sq,hs]
  simp only [hn,mul_pow,hs] at h
  exact h.trans (mul_le_mul_of_nonneg_left (square_cost a hx hu ht B hw)
    (sum_nonneg fun _ _ => nt ..))
end MX73
