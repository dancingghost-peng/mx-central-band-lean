import Diag73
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

namespace Shift
variable {A : Finset ℕ} {M N p r : ℕ}


variable {α : ℕ → ℂ}

def T (M N d : ℕ) := (M:ℝ)*N^2/(d:ℝ)^2

theorem cap_le (hw : 0 < w) (h : w ≤ M*N) :
    cap M N w ≤ MX53.B*(14*T M N w+7*M*N/(w:ℝ)) := by
  have hb := MX53.bp
  have hh : 1 ≤ (M:ℝ)*N/w := (one_le_div (by positivity)).mpr (by exact_mod_cast h)
  apply le_trans (b:=(2*N/(w:ℝ)+1)*(MX53.B*(7*M*N/(w:ℝ))))
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    simp only [div_eq_mul_inv] at hh ⊢
    linarith
  exact le_of_eq (by unfold T;ring)

theorem cap_base (hd : 0 < d) (hn : d ≤ N) (hm : 0 < M) :
    cap M N d ≤ 21*MX53.B*T M N d := by
  apply (cap_le hd (hn.trans (Nat.le_mul_of_pos_left N hm))).trans
  have he : (M:ℝ)*N/d ≤ T M N d := by
    unfold T; field_simp;rw [sq];gcongr
  have hh : 7*(M:ℝ)*N/d ≤ 7*T M N d := by
    simp only [div_eq_mul_inv] at he ⊢
    linarith
  have := MX53.bp
  nlinarith only [mul_le_mul_of_nonneg_left hh (by linarith : 0 ≤ MX53.B)]

theorem per (a : Room H) (b : Block H M N A) (hd : 0 < d) (hn : d ≤ N)
    (hp : 0 < p) (hl : d*p ≤ M*N) (hx : X.Coprime (d*p))
    (ha : ∀ n ∈ A, ‖α n‖ ≤ 1) :
    diag M A α X d p ≤ 14*MX53.B*T M N d*(5/(p:ℝ)^2+d/(p*(N:ℝ))) := by
  apply (diag_bound a b hd hp hx ha).trans
  apply (add_le_add (mul_le_mul_of_nonneg_left (cap_le (Nat.mul_pos hd hp) hl) (by norm_num : (0:ℝ) ≤ 2))
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (cap_base hd hn b.m) (by norm_num :
      (0:ℝ) ≤ 2)) (sq_nonneg (p:ℝ)))).trans
  have := b.n
  apply le_of_eq
  unfold T
  rw [Nat.cast_mul]
  field_simp
  ring

theorem invoice (a : Room H) (b : Block H M N A) (hd : 0 < d) (hn : d ≤ N)
    (hr : 0 < r) (hl : d*(2*r) ≤ M*N) (hp : P ⊆ Icc r (2*r))
    (hx : ∀ p ∈ P, X.Coprime (d*p)) (ha : ∀ n ∈ A, ‖α n‖ ≤ 1) :
    ∑ p ∈ P, diag M A α X d p ≤ 28*MX53.B*T M N d*(5/(r:ℝ)+d/(N:ℝ)) := by
  have hb := MX53.bp
  have hN := b.n
  have hT : 0 ≤ T M N d := by unfold T;positivity
  apply le_trans (b:=∑ _ ∈ P, 14*MX53.B*T M N d*(5/(r:ℝ)^2+d/(r*(N:ℝ))))
  · apply sum_le_sum
    intro p hm
    obtain ⟨hl',hu⟩ := mem_Icc.mp (hp hm)
    apply (per a b hd hn (hr.trans_le hl') ((Nat.mul_le_mul_left _ hu).trans hl) (hx p hm) ha).trans
    gcongr
  have he : P.card ≤ 2*r := (card_le_card hp).trans (by rw [Nat.card_Icc];omega)
  rw [sum_const,nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr he) (by positivity :
    0 ≤ 14*MX53.B*T M N d*(5/(r:ℝ)^2+d/(r*(N:ℝ))))).trans
  apply le_of_eq
  push_cast;field_simp
  ring
end Shift
end MX73
