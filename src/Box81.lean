import Stage80
open Finset Filter
noncomputable section
namespace MX81
open MX Real MX79
open MX80
open scoped FourierTransform ComplexConjugate
open MX53 (tau tn)
open MX76 (Env slack76 environs)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
variable {H X M N m n p q r g t a b k s w v l u i j d : ℕ}
variable {P Q S : Finset ℕ} {G A B U : ℝ} {c f : ℕ → ℝ}

def box (H : ℕ) (B : ℝ) :=
  (Icc 1 ⌊(H:ℝ)^(1/2:ℝ)*V H B⌋₊).filter fun q : ℕ => (H:ℝ)^(1/2:ℝ) ≤ q*V H B

theorem pos_q (ha : q ∈ box H B) : 0 < q := (mem_Icc.mp (mem_filter.mp ha).1).1

theorem low_q (h : Stage H B) (hq : q ∈ MX48.moduli H X B) :
    (H:ℝ)^(1/2:ℝ) ≤ q * V H B := by
  have ha := MX48.moduli_gt H X B q hq
  have hb := (mem_filter.mp hq).2.1
  have hl := h.room.pos
  have hh := h.small.bigR
  have hu := mul_le_mul_of_nonneg_right (le_abs_self B) (Real.log_nonneg h.room.oneL)
  have ht : logScale H = Real.log 2 + Real.log H :=
    Real.log_mul (by norm_num) (by positivity)
  rw [Thin,abs_le] at hb
  rw [V,←Real.log_le_log_iff (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),Real.log_rpow (by positivity),
    Real.log_rpow (by positivity)]
  linarith [hb.1,Real.log_pos (by norm_num : (1:ℝ)<2),Real.log_nonneg h.room.oneL]

theorem enlarge (h : Stage H B) (X : ℕ) : MX48.moduli H X B ⊆ box H B := by
  intro q hq
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(MX48.moduli_gt H X B q hq).le,
    Nat.le_floor (qV h hq)⟩,low_q h hq⟩

theorem box_count (h : Stage H B) : ((box H B).card:ℝ)^2 ≤ (H:ℝ)*V H B^2 := by
  have hv := oneV h
  apply squareV h (by positivity)
  have hi := card_le_card (show box H B ⊆ Icc 1 ⌊(H:ℝ)^(1/2:ℝ)*V H B⌋₊ from filter_subset ..)
  rw [Nat.card_Icc,Nat.add_sub_cancel] at hi
  exact (Nat.cast_le.mpr hi).trans (Nat.floor_le (by positivity))

theorem box_volume (ha : q ∈ box H B) (hb : d ∈ box H B)
    (hg : (q.gcd d:ℝ) ≤ gate H) :
    (H:ℝ) ≤ (q.lcm d:ℝ)*(gate H*V H B^2) := by
  have hi := (mem_filter.mp ha).2
  have hj := (mem_filter.mp hb).2
  have hx : (q.gcd d:ℝ) * q.lcm d = (q:ℝ)*d := by exact_mod_cast Nat.gcd_mul_lcm q d
  have he := mul_le_mul hi hj (by positivity) ((by positivity : (0:ℝ)≤(H:ℝ)^(1/2:ℝ)).trans hi)
  rw [←sq,←Real.rpow_mul_natCast (by positivity),show (1:ℝ)/2*↑(2:ℕ)=1 by norm_num,
    Real.rpow_one,mul_mul_mul_comm,←sq,←hx] at he
  apply he.trans
  rw [mul_comm (q.gcd d:ℝ),mul_assoc]
  gcongr

end MX81

