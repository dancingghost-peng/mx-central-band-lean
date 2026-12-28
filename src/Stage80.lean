import Thin80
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

def V (H : ℕ) (B : ℝ) := logScale H^(|B|+1)
def energy (H N : ℕ) (B : ℝ) := (N:ℝ)^3 * V H B^4 * logScale H^500
def gain (H N : ℕ) (B : ℝ) (k : ℕ) := energy H N B ^ ((k:ℝ)⁻¹)
structure Stage (H : ℕ) (B : ℝ) : Prop where
  room : MX53.Room H
  small : MX49.Small H (4*(|B|+1)+541)

theorem stages (B : ℝ) : ∀ᶠ H : ℕ in atTop, Stage H B := by
  filter_upwards [MX53.room53,MX49.small (4*(|B|+1)+541)] with H h u
  exact ⟨h,u⟩

theorem oneV (h : Stage H B) : 1 ≤ V H B := Real.one_le_rpow h.room.oneL (by positivity)

theorem qV (h : Stage H B) (hq : q ∈ MX48.moduli H X B) :
    (q:ℝ) ≤ (H:ℝ)^(1/2:ℝ) * V H B := by
  have ha := MX48.moduli_gt H X B q hq
  have hb := (mem_filter.mp hq).2.1
  have he := h.room.large
  have hl := h.room.pos
  have hh := h.small.bigR
  have hc : Real.log 2 ≤ Real.log (logScale H) :=
    Real.log_le_log (by norm_num) (by linarith)
  have hu := mul_le_mul_of_nonneg_right (le_abs_self B) (Real.log_nonneg h.room.oneL)
  have ht : logScale H = Real.log 2 + Real.log H :=
    Real.log_mul (by norm_num) (by positivity)
  rw [Thin,abs_le] at hb
  rw [V,←Real.log_le_log_iff (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),Real.log_rpow (by positivity),
    Real.log_rpow (by positivity)]
  linarith [hb.2,Real.log_pos (by norm_num : (1:ℝ)<2)]

theorem squareV (_h : Stage H B) {A : ℝ} (ha : 0 ≤ A)
    (hb : A ≤ (H:ℝ)^(1/2:ℝ) * V H B) :
    A^2 ≤ (H:ℝ)*V H B^2 := by
  apply (pow_le_pow_left₀ ha hb 2).trans
  rw [mul_pow,←Real.rpow_mul_natCast (by positivity),show (1:ℝ)/2*↑(2:ℕ)=1 by norm_num,
    Real.rpow_one]

theorem lV (h : Stage H B) (hq : q ∈ MX48.moduli H X B) (hd : d ∈ MX48.moduli H X B) :
    (q.lcm d:ℝ) ≤ (H:ℝ)*V H B^2 := by
  have hq' := MX48.moduli_gt H X B q hq
  have hd' := MX48.moduli_gt H X B d hd
  have hi : (q.lcm d:ℝ) ≤ (q:ℝ)*d := by
    exact_mod_cast Nat.le_of_dvd (by positivity : 0<q*d) (Nat.lcm_dvd (dvd_mul_right q d)
      (dvd_mul_left d q))
  have hj := oneV h
  apply hi.trans
  apply le_trans _ (squareV h (by positivity) (le_refl _))
  rw [sq]
  exact mul_le_mul (qV h hq) (qV h hd) (by positivity) (by positivity)

theorem countV (h : Stage H B) (hs : Q ⊆ MX48.moduli H X B) :
    (Q.card:ℝ)^2 ≤ (H:ℝ)*V H B^2 := by
  have hj := oneV h
  apply squareV h (by positivity)
  have hh : Q ⊆ Icc 1 ⌊(H:ℝ)^(1/2:ℝ)*V H B⌋₊ := by
    intro q hq
    exact mem_Icc.mpr ⟨(MX48.moduli_gt H X B q (hs hq)).le,Nat.le_floor (qV h (hs hq))⟩
  have ha := card_le_card hh
  rw [Nat.card_Icc,Nat.add_sub_cancel] at ha
  exact (Nat.cast_le.mpr ha).trans (Nat.floor_le (by positivity))

theorem budgetV (h : Stage H B) :
    V H B^4 * logScale H^541 ≤ (H:ℝ)^(1/10:ℝ) := by
  have hh := h.small.bigR
  have hl := h.room.pos
  rw [V,←Real.rpow_mul_natCast hl.le,←Real.rpow_natCast (logScale H) 541,
    ←Real.rpow_add hl,←Real.log_le_log_iff (by positivity) (by positivity),
    Real.log_rpow hl,Real.log_rpow (by positivity)]
  have ht := h.small.thin
  unfold MX49.ε at ht
  push_cast
  linarith [Real.log_pos hh]

end MX80

