import Actual87
import Margin87
open Filter Real
noncomputable section
namespace MX87
open MX MX19 MX48 MX49
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 16000
variable {H n N : ℕ} {B : ℝ}

theorem broad (s : Small H (|B|+500)) (a : MX53.Room H)
    (hl : Labels.lower H < n) (hu : n ≤ H/2) :
    0 < width87 H n (|B|+70) ∧ width87 H n (|B|+70) < 1/100000 := by
  apply width_ok _ a hl hu
  rw [abs_of_nonneg (by positivity : (0:ℝ) ≤ |B|+70),show |B|+70+430 = |B|+500 by ring]
  exact s

theorem shift_rate {l r a b z Z : ℝ} (hr : 0 < r)
    (hlr : |l-r| ≤ 7*log 2) (h : |a-b| ≤ 7*log 2)
    (hx : a=z*l) (hy : b=Z*r) (hz : 0 ≤ z) (hu : z ≤ 1) :
    |z-Z| ≤ 14*log 2/r := by
  rw [le_div_iff₀ hr,←abs_of_pos hr,←abs_mul,sub_mul,←hy]
  have hv := mul_le_mul_of_nonneg_left hlr hz
  rw [←abs_of_nonneg hz,←abs_mul,abs_of_nonneg hz] at hv
  have hm := hv.trans (mul_le_of_le_one_left
    (by have := log_pos (by norm_num : (1:ℝ)<2);positivity) hu)
  rw [abs_le,mul_sub,←hx] at hm
  rw [abs_le] at h ⊢
  constructor <;> linarith

theorem perturb {z k m Z K M w W δ : ℝ} (old : MX87margin.usable W z k)
    (low : 13/100 ≤ z) (pos : 0 ≤ W) (den : z+k+m=1) (den' : Z+K+M=1)
    (dr : δ ≤ 1/10000000) (gap : w+2*δ ≤ W)
    (j : |z-Z| ≤ δ) (u : |k-K| ≤ δ) (v : |m-M| ≤ δ) :
    usable w Z K ∨ usable w Z M := by
  have h := (MX87margin.split pos low old).2.1
  rcases old with ⟨s,l,r⟩
  rw [abs_le] at j u v
  by_cases o : K ≤ M
  · left
    refine ⟨by linarith,by linarith,?_⟩
    rcases r with r|r
    · exact Or.inl (by linarith)
    exact Or.inr ⟨by linarith,by linarith [r.2]⟩
  right
  refine ⟨by linarith,by linarith,?_⟩
  rcases r with r|r
  · exact Or.inl (by linarith)
  exact Or.inr ⟨by linarith,by linarith [r.2]⟩

theorem transfer (s : Small H B) (a : MX53.Room H)
    (hl : Labels.lower H < N) (hu : N ≤ H/2)
    (hN : |log n-log N| ≤ 7*log 2) (hn : 0 < log n)
    (hw : width87 H n (|B|+70) < 1/100000)
    {z k m Z K M : ℝ}
    (old : MX87margin.usable (width87 H n (|B|+70)) z k)
    (low : 13/100 ≤ z) (lk : 0 ≤ k) (lm : 0 ≤ m)
    (den : z+k+m=1) (den' : Z+K+M=1)
    (j : |z*log n-Z*log N| ≤ 7*log 2) (u : |k*log n-K*log N| ≤ 7*log 2)
    (v : |m*log n-M*log N| ≤ 7*log 2) :
    usable (width87 H N B) Z K ∨ usable (width87 H N B) Z M := by
  have h := (s.mass hl hu).1
  rw [logb,le_div_iff₀ (log_pos s.bigR)] at h
  have ht := s.tiny
  unfold ε at h ht
  have h₂ := log_pos (by norm_num : (1:ℝ)<2)
  have hL := MX72.two_log a
  have hL' := h₂.trans_le hL
  have h₁ : 0 < log N := by linarith
  let W := width87 H n (|B|+70)
  have hp : 0 ≤ W := by unfold W width87;positivity
  have hv : W * log n = (|B|+500)*log (logScale H) := by
    unfold W width87
    rw [div_mul_cancel₀ _ hn.ne',abs_of_nonneg (by positivity : (0:ℝ) ≤ |B|+70)]
    ring
  refine perturb (δ:=14*log 2/log N) old low hp den den' ?_ ?_ ?_ ?_ ?_
  · rw [div_le_iff₀ h₁];linarith
  · change width87 H N B + _ ≤ W
    unfold width87
    rw [←mul_div_assoc,←add_div,div_le_iff₀ h₁]
    have hm := mul_le_mul_of_nonneg_left (abs_le.mp hN).2 hp
    have hW : W ≤ 1 := hw.le.trans (by norm_num)
    linarith [mul_le_mul_of_nonneg_right hW h₂.le]
  · exact shift_rate h₁ hN j rfl rfl (by linarith) (by linarith)
  · exact shift_rate h₁ hN u rfl rfl lk (by linarith)
  · exact shift_rate h₁ hN v rfl rfl lm (by linarith)

end MX87
#print axioms MX87.transfer
