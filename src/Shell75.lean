import Level75
open Finset Filter
noncomputable section
namespace MX75
open MX MX19 MX19.Estimate MX19.Estimate.Spec
open MX72 (centralTags)
open MX73 (allowed primes liftD changes old price)
open MX74 (floorSide gap chargeTag Sieve)
open Real
open scoped FourierTransform Classical ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 20000
variable {H d X M N l u R Z r W k t : ℕ} {P : Finset ℕ} {B : ℝ}

open MX54 (Ch prim LS)
open MX55 (barrier size)
open MX72 (keep D)
open MX48 (Ax)
variable {a b : ℕ → ℂ} {v q Y j : ℕ} {e : Ax} {Q : Finset ℕ}

def shell (H Y j : ℕ) := (levels H Y).filter fun d => Nat.log 2 d = j

theorem in_shell (hd : d ∈ shell H Y j) :
    2 ≤ d ∧ d ≤ Y ∧ 2^j ≤ d ∧ d ≤ 2*2^j ∧ logScale H^100 ≤ (d:ℝ) := by
  obtain ⟨h,rfl⟩ := mem_filter.mp hd
  obtain ⟨hx,hb⟩ := mem_filter.mp h
  obtain ⟨hp,hu⟩ := mem_Icc.mp hx
  refine ⟨hp,hu,Nat.pow_log_le_self _ (by omega),?_,(Nat.floor_lt (by positivity) |>.mp hb).le⟩
  rw [mul_comm,←pow_succ]
  exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) d).le

theorem scalar {x y m L : ℝ} (hl : 1 ≤ L) (hx : 0 < x) (h1 : x ≤ y)
    (h2 : L^100 ≤ 2*x) (h3 : y*L^128 ≤ m) :
    1/x * (((2*x)^2 + m)*(m*MX53.B^2)) ≤ 6*MX53.B^2*m^2/L^100 := by
  have hp : 0 < L := by linarith
  have hy : 0 < y := hx.trans_le h1
  have hm : 0 ≤ m := le_trans (by positivity) h3
  have h4 : x*L^100 ≤ m :=
    (mul_le_mul h1 (pow_le_pow_right₀ hl (by decide)) (by positivity) hy.le).trans h3
  calc
    _ = (4*x+m/x)*(m*MX53.B^2) := by field_simp;ring
    _ ≤ (4*(m/L^100)+2*m/L^100)*(m*MX53.B^2) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply add_le_add (mul_le_mul_of_nonneg_left ((le_div_iff₀ (by positivity)).mpr h4) (by norm_num))
      rw [div_le_div_iff₀ hx (by positivity)]
      nlinarith only [mul_le_mul_of_nonneg_left h2 hm]
    _ = _ := by ring

theorem one_shell (ls : LS) (hl : MX53.Room H) (ha : ∀ n, ‖a n‖ ≤ MX53.B)
    (hY : (Y:ℝ)*logScale H^128 ≤ M) (v j : ℕ) :
    (∑ d ∈ shell H Y j, packet a M v d/d) ≤ 6*MX53.B^2*(M:ℝ)^2/logScale H^100 := by
  have hl' := hl.pos
  by_cases hn : (shell H Y j).Nonempty
  · obtain ⟨i,hi⟩ := hn
    obtain ⟨_,hu,h1,h2,h3⟩ := in_shell hi
    let x : ℝ := ↑(2^j:ℕ)
    have hp : 0 < x := by unfold x;positivity
    have hx : x ≤ Y := Nat.cast_le.mpr (h1.trans hu)
    have hh : logScale H^100 ≤ 2*x := h3.trans (by unfold x;exact_mod_cast h2)
    apply le_trans _ (scalar hl.oneL hp hx hh hY)
    apply le_trans (b:=1/x * ∑ d ∈ shell H Y j, packet a M v d)
    · rw [mul_sum]
      apply sum_le_sum
      intro d hd
      rw [one_div,inv_mul_eq_div]
      exact div_le_div_of_nonneg_left (packet_nn ..) hp (Nat.cast_le.mpr (in_shell hd).2.2.1)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hs : shell H Y j ⊆ Icc 2 (2*2^j) :=
      fun d h => mem_Icc.mpr ⟨(in_shell h).1,(in_shell h).2.2.2.1⟩
    apply (sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => packet_nn ..).trans
    simpa only [x,Nat.cast_mul,Nat.cast_ofNat] using initial ls ha M v (2*2^j)
  rw [not_nonempty_iff_eq_empty.mp hn,sum_empty]
  positivity

end MX75
