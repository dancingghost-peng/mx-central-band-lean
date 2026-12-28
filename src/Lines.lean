import LogWave
open MeasureTheory Real FourierTransform
open scoped FourierTransform SchwartzMap RealInnerProductSpace ContDiff
noncomputable section
namespace MX18
set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace Test

def cost (p : Test) : ℕ → ℝ
 | 0 => p.mass
 | n+1 => 2*(p.down.cost n + p.down.diff.cost n)

def cover (p : Test) (s w : ℝ) : ℕ → ℝ
 | 0 => ‖p.wave s w‖^2
 | n+1 => 2*(p.down.cover s w n + p.down.diff.cover s w n)

theorem cover_int (p : Test) (s : ℝ) (n : ℕ) :
    Integrable (fun w => p.cover s w n) ∧ (∫ w, p.cover s w n) = p.cost n := by
  induction n generalizing p with
  | zero => exact ⟨p.wave_L2 s,p.energy s⟩
  | succ n ih =>
    obtain ⟨ha,ea⟩ := ih p.down
    obtain ⟨hb,eb⟩ := ih p.down.diff
    simp only [cover,cost]
    refine ⟨(ha.add hb).const_mul 2,?_⟩
    rw [integral_const_mul, integral_add ha hb, ea, eb]

theorem cover_pos (p : Test) (s w : ℝ) (n : ℕ) : 0 ≤ p.cover s w n := by
  induction n generalizing p with
  | zero => rw [cover]; exact sq_nonneg _
  | succ n ih => rw [cover]; exact mul_nonneg (by norm_num) (add_nonneg (ih _) (ih _))

theorem cover_bound (p : Test) (s w : ℝ) (n : ℕ) :
    (|s|^n * ‖p.wave s w‖)^2 ≤ ((1+|w|)^n)^2 * p.cover s w n := by
  induction n generalizing p with
  | zero => simp [cover]
  | succ n ih =>
    let u := |s|^n * ‖p.down.wave s w‖
    let v := |s|^n * ‖p.down.diff.wave s w‖
    have ha : u^2 ≤ _ := ih p.down
    have hb : v^2 ≤ _ := ih p.down.diff
    have hc : (u+v)^2 ≤ ((1+|w|)^n)^2 * (2*(p.down.cover s w n + p.down.diff.cover s w n)) := by
      nlinarith only [ha,hb,sq_nonneg (u-v)]
    rw [cover, pow_succ |s| n, pow_succ (1+|w|) n]
    calc
      _ ≤ ((1+|w|)*(u+v))^2 := by
        apply pow_le_pow_left₀ (by positivity)
        exact le_trans (le_of_eq (mul_assoc _ _ _))
          ((mul_le_mul_of_nonneg_left (p.shift_norm s w) (pow_nonneg (abs_nonneg s) n)).trans
            (le_of_eq (by unfold u v; ring)))
      _ ≤ _ := by
        rw [mul_pow]
        exact (mul_le_mul_of_nonneg_left hc (sq_nonneg _)).trans (le_of_eq (by ring))
end Test

/-- These are the raw vertical-line bounds of BK (6.2), scaled to τ=4πw.
No assumption about any twisted test function or Fourier coefficient. -/
def SymbolBound (m : ℝ → ℂ) (n : ℕ) (C : ℝ) :=
  ∀ w, ‖m w‖ * (1+|w|)^n ≤ C

def pair (m : ℝ → ℂ) (p q : Test) (s t : ℝ) :=
  ∫ w, m w * p.wave s w * q.wave t w

theorem line_left (p q : Test) {m : ℝ → ℂ} {C : ℝ} {n : ℕ}
    (hm : SymbolBound m n C) (s t : ℝ) :
    |s|^n * ‖pair m p q s t‖ ≤ C * (p.cost n + q.mass) := by
  obtain ⟨hp,ep⟩ := p.cover_int s n
  have hq := q.wave_L2 t
  unfold pair
  rw [← ep, ← q.energy t, ← integral_add hp hq, ← integral_const_mul]
  rw [← Real.norm_of_nonneg (pow_nonneg (abs_nonneg s) n), ← norm_smul,
    ← integral_smul]
  apply norm_integral_le_of_norm_le ((hp.add hq).const_mul C)
  filter_upwards with w
  simp only [norm_smul,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (abs_nonneg s) n),
    norm_mul, Pi.add_apply]
  let R := (1+|w|)^n
  let a := |s|^n * ‖p.wave s w‖
  let b := ‖q.wave t w‖
  have hr : 0 < R := by unfold R; positivity
  have hh : a^2 ≤ R^2 * p.cover s w n := p.cover_bound s w n
  have he : a*b ≤ R*(p.cover s w n+b^2) := by
    apply le_of_mul_le_mul_left _ hr
    nlinarith only [sq_nonneg (a-R*b),hh,sq_nonneg a,sq_nonneg (R*b)]
  calc
    _ = ‖m w‖*(a*b) := by unfold a b; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left he (norm_nonneg _)
    _ ≤ _ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hm w) (add_nonneg (p.cover_pos _ _ _) (sq_nonneg _))

theorem pair_comm (m : ℝ → ℂ) (p q : Test) (s t : ℝ) :
    pair m p q s t = pair m q p t s := by
  apply integral_congr_ae
  filter_upwards with w
  ring
end MX18
