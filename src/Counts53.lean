import Room53
open Finset Filter
noncomputable section
namespace MX53
open MX MX18 MX19 MX19.Estimate MX48 MX49
open scoped FourierTransform ContDiff Classical
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 18000
open Real MX50 MX52A
variable {H W X i d R : ℕ} {hw : 0 < W} {κ : Key} {Q : Finset ℕ} {hq : ∀ q ∈ Q, 1 < q}

variable {j v U D : ℕ} {r : ℤ}

theorem counts (a : Room H) :
    ((indices H).card:ℝ) ≤ (logScale H)^8 ∧
    ∀ X b, ((bands (moduli H X b)).card:ℝ) ≤ (logScale H)^2 := by
  have hh := a.big
  have hx : (2:ℝ) ≤ H := by exact_mod_cast hh
  have hc : 0 < log 2 := log_pos (by norm_num)
  have h := a.one
  have hk : (Nat.log 2 H:ℝ)+1 ≤ (1/log 2+1)*log H := by
    rw [←natFloor_logb_natCast]
    push_cast
    have hv := Nat.floor_le (show 0 ≤ logb 2 H from logb_nonneg (by norm_num) (by linarith))
    simp only [logb,div_eq_mul_inv] at hv ⊢
    linarith
  have hi : (Nat.log 2 H:ℝ)+1 ≤ (logScale H)^2 := hk.trans (by
    rw [sq];exact mul_le_mul a.base a.lo (by linarith) a.pos.le)
  constructor
  · apply (Nat.cast_le.mpr (counted H)).trans
    push_cast
    exact (pow_le_pow_left₀ (by positivity) hi 4).trans (by rw [←pow_mul])
  intro X b
  have he : bands (moduli H X b) ⊆ range (Nat.log 2 H+1) := by
    intro n hn
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hn
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (mem_Icc.mp (mem_filter.mp hq).1).2))
  apply (Nat.cast_le.mpr (card_le_card he)).trans
  rw [card_range];push_cast;exact hi

theorem fine (a : Room H) :
    (2*(width H:ℝ))^4 ≤ (logScale H)^161 := by
  have hl := a.pos
  have ht : (width H:ℝ) ≤ 2*(logScale H)^40 := by
    unfold width
    linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ (logScale H)^40),one_le_pow₀ a.oneL (n:=40)]
  calc
    _ ≤ (2*(2*(logScale H)^40))^4 := by gcongr
    _ = 256*(logScale H)^160 := by ring
    _ ≤ logScale H*(logScale H)^160 := by gcongr;linarith [a.large]
    _ = _ := by ring

theorem fine_count (a : Room H) (hw : 0 < width H) (X i t : ℕ) :
    ((((lab H i).grid hw).prune X).good (Labels.lower H) t).card ≤ (2*width H)^4 ∧
     (((((lab H i).grid hw).prune X).good (Labels.lower H) t).card:ℝ) ≤ (logScale H)^161 :=
  ⟨good_count .., (show (((((lab H i).grid hw).prune X).good (Labels.lower H) t).card:ℝ) ≤
    (2*(width H:ℝ))^4 by exact_mod_cast good_count H i hw X t).trans (fine a)⟩
end MX53
