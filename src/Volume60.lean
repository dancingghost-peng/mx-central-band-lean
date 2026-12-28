import Rates60
open Finset Filter
noncomputable section
namespace MX60
open MX59 MX49
open MX MX18 MX19 MX19.Estimate MX19.Estimate.Spec MX58
open scoped FourierTransform ContDiff Classical SchwartzMap
open Real MeasureTheory FourierTransform
set_option autoImplicit false
set_option maxHeartbeats 5400000
set_option maxRecDepth 18000

open MX48
variable {H i d W R X : ℕ} (f : MX57.Frame H i d)

include f

theorem span60 (h : 64 ≤ (H:ℝ)) : 5*((K H i).n:ℝ) ≤ (H:ℝ)^4 := by
  have hk : (K H i).n ≤ H := (Nat.le_mul_of_pos_right _ f.jp).trans
    ((Nat.le_mul_of_pos_left (N H i).n (M H i).pos).trans (MX57.volume f))
  exact (mul_le_mul (by linarith : (5:ℝ) ≤ H) (by exact_mod_cast hk : ((K H i).n:ℝ) ≤ H) (by positivity)
    (by positivity)).trans (by rw [←sq];exact pow_le_pow_right₀ (by linarith) (by decide))

theorem prod60 (c : ℕ) (hc : 4*(c:ℝ) ≤ T H) :
    4*((K H i).n:ℝ)*(H:ℝ)^(rowZ H i)*(Qs d).n*c ≤ (T H)^3*H*firstCut H i d := by
  have hh := f.h
  have hm := (M H i).pos
  have hp := (N H i).pos
  have hu : (1:ℝ) ≤ firstCut H i d := by exact_mod_cast f.first_info.1
  have ht := (base_rates f).1
  have hx : ((M H i).n:ℝ)*(N H i).n ≤ H := by exact_mod_cast MX57.volume f
  have hn : ((Qs d).n:ℝ) ≤ 2*firstCut H i d*(M H i).n := by
    have e : ((Qs d).n:ℝ)*(H:ℝ)^MX49.α/(M H i).n < (firstCut H i d:ℝ)+1 :=
      Nat.lt_floor_add_one _
    rw [div_lt_iff₀ (by positivity)] at e
    apply (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_rpow hh.le
      (by unfold MX49.α;norm_num : 0 ≤ MX49.α))).trans
    exact e.le.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  have ht' : 2*(4*(c:ℝ)) ≤ (T H)^3 := by
    nlinarith [pow_le_pow_right₀ (show 1 ≤ T H by linarith) (by decide : 2 ≤ 3)]
  calc
    _ = 4*((N H i).n:ℝ)*(Qs d).n*c := by rw [row_n f];ring
    _ ≤ 4*((N H i).n:ℝ)*(2*firstCut H i d*(M H i).n)*c := by gcongr
    _ = 2*(4*(c:ℝ))*((M H i).n*(N H i).n:ℝ)*firstCut H i d := by ring
    _ ≤ _ := by gcongr

theorem thin60 (c : ℕ) (hc : 4*(c:ℝ) ≤ T H) :
    1+4*(c:ℝ)*firstCut H i d/(H:ℝ)^(rowZ H i) ≤ T H := by
  have hj : 0 < (J H i:ℝ) := by exact_mod_cast f.jp
  have hl : 2*(firstCut H i d:ℝ) < J H i := by exact_mod_cast f.first_info.2.2.2.2
  rw [row_j f]
  have ht := (base_rates f).1
  have h : 4*(c:ℝ)*firstCut H i d/(J H i:ℝ) ≤ 2*c := by
    rw [div_le_iff₀ hj]
    nlinarith [mul_le_mul_of_nonneg_left hl.le (Nat.cast_nonneg (α:=ℝ) c)]
  linarith

theorem c_max {s : Lane} (he : s.K=K H i) (ha : s.J₁ ≤ 2*J H i) (hb : s.J₂ ≤ 2*J H i) :
    s.C ≤ 4*(H:ℝ)^2 := by
  have he' := s.vol
  rw [he] at he'
  have h₁ : (s.J₁:ℝ) ≤ 2*J H i := by exact_mod_cast ha
  have h₂ : (s.J₂:ℝ) ≤ 2*J H i := by exact_mod_cast hb
  have hv : ((K H i).n:ℝ)*J H i ≤ H := by
    exact_mod_cast (Nat.le_mul_of_pos_left (N H i).n (M H i).pos).trans (MX57.volume f)
  have hj : (J H i:ℝ) ≤ H := by exact_mod_cast MX57.Jle f
  calc
    _ ≤ s.C*s.g := le_mul_of_one_le_right s.posC.le (by exact_mod_cast s.hg)
    _ = _ := he'
    _ ≤ ((K H i).n:ℝ)*(2*J H i)*(2*J H i) := by gcongr
    _ = 4*((K H i).n*J H i:ℝ)*J H i := by ring
    _ ≤ _ := by rw [sq,←mul_assoc 4 (H:ℝ) (H:ℝ)];gcongr

end MX60
