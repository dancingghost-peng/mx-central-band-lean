import End51
open Finset Filter
noncomputable section
namespace MX52
open MX MX18 MX19 MX19.Estimate MX48 MX49
open scoped FourierTransform ContDiff Classical
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 18000
open Real MX19.Estimate.Spec MX50
variable {H i X d R U j v : ℕ} {r : ℤ} {e : ℤ × ℕ}

def θ : ℝ := β/2
def osc (H : ℕ) := (H:ℝ)^θ
def Tight (H : ℕ) : Prop := 16*(logScale H)^20*(H:ℝ)^α ≤ osc H
theorem tight_eventually : ∀ᶠ H in atTop, Tight H := by
  have hg : 0 < 600*(θ-α) := by unfold θ α β; norm_num
  filter_upwards [slow_log hg (16*2^20) 20,eventually_ge_atTop 2] with H hs hh
  have h : (2:ℝ) ≤ H := by exact_mod_cast hh
  have hp : (0:ℝ) < H := by linarith
  have hv : (logScale H)^20 ≤ (2*log H)^20 := by
    apply pow_le_pow_left₀ (log_nonneg (by linarith : (1:ℝ) ≤ 2*H))
    rw [log_mul (by norm_num) hp.ne']
    linarith [log_le_log (by norm_num : (0:ℝ)<2) h]
  unfold Tight osc
  calc
    _ ≤ 16*(2*log H)^20*(H:ℝ)^α := by gcongr
    _ = (16*2^20*(log H)^20)*(H:ℝ)^α := by ring
    _ ≤ slack (600*(θ-α)) H * (H:ℝ)^α := by gcongr
    _ = _ := by unfold slack;rw [←rpow_add hp];congr 1;ring

theorem one_osc (f : Frame H i d) : 1 ≤ osc H :=
  Real.one_le_rpow f.h.le (by unfold θ β;norm_num)

theorem tight_room (f : Frame H i d) (hi : i ∈ indices H) (htight : Tight H) :
    (firstCut H i d:ℝ) * H ≤ osc H*(Qs d).n*(N H i).n := by
  have hp := zero_lt_one.trans f.h
  have hx : 0 < logScale H := log_pos (by linarith [f.h] : (1:ℝ) < 2*H)
  have hs := (div_le_iff₀ (pow_pos hx 20)).mp (scale_table hi)
  have hn : ((N H i).n:ℝ) = (K H i).n*(J H i:ℝ) := by rw [←Nat.cast_mul]; rfl
  rw [← hn] at hs
  calc
    _ ≤ (firstCut H i d:ℝ) * (16*((M H i).n*((N H i).n:ℝ))*(logScale H)^20) := by gcongr
    _ = ((firstCut H i d:ℝ)*(M H i).n)*(16*(logScale H)^20)*(N H i).n := by ring
    _ ≤ ((Qs d).n*(H:ℝ)^α)*(16*(logScale H)^20)*(N H i).n := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right f.first_info.2.1 (by positivity)) (by positivity)
    _ = (16*(logScale H)^20*(H:ℝ)^α)*(Qs d).n*(N H i).n := by ring
    _ ≤ _ := by gcongr; exact htight

theorem params (f : Frame H i d) (hi : i ∈ indices H) (htight : Tight H) (a : Axes H i X j) (hX : X < 2*H)
    {k : ℕ} (hk : k ∈ ks H i r) {l : ℤ} (hl : l.natAbs ≤ firstCut H i d) :
    let q := ((Qs d).n:ℝ)
    let b := (k:ℝ)*j
    |b/(N H i).n| ≤ 16 ∧
    |((M H i).n*l/q)/osc H| ≤ 16 ∧ |(l*X/q/b)/osc H| ≤ 16 := by
  intro q b
  have ht := one_osc f
  have hp : 0 < osc H := by linarith
  have hq : 0 < q := by unfold q;exact_mod_cast (Qs d).pos
  have hn : 0 < ((N H i).n:ℝ) := by exact_mod_cast (N H i).pos
  have hl' : |(l:ℝ)| ≤ firstCut H i d := by exact_mod_cast (show |l| ≤ (firstCut H i d:ℤ) by rw [←Int.natCast_natAbs];exact_mod_cast hl)
  have hs := MX50.span hk
  have hb : 0 < b := by have := a.big;have := hs.1.1; unfold b; positivity
  have hv : ((N H i).n:ℝ) ≤ 2*b := by
    have he : (N H i).n ≤ 2*k*j := Nat.mul_le_mul hs.2 a.span.2.1
    unfold b; rw [←mul_assoc]; exact_mod_cast he
  have hw : b ≤ 10*(N H i).n := by
    have he : k*j ≤ 10*(N H i).n := (Nat.mul_le_mul hs.1.2 a.span.2.2.le).trans
      (by change _ ≤ 10*((K H i).n*J H i); unfold J;apply le_of_eq;ring)
    unfold b; exact_mod_cast he
  refine ⟨by rw [abs_of_pos (by positivity : 0 < b/(N H i).n),div_le_iff₀ hn];linarith,?_,?_⟩
  · have hα : (H:ℝ)^α ≤ osc H := Real.rpow_le_rpow_of_exponent_le f.h.le
      (by unfold α θ β;norm_num)
    rw [abs_div,abs_div,abs_mul,abs_of_pos hp,abs_of_pos hq,abs_of_nonneg (Nat.cast_nonneg _),
      div_le_iff₀ hp,div_le_iff₀ hq,mul_comm ((M H i).n:ℝ)]
    apply (mul_le_mul_of_nonneg_right hl' (Nat.cast_nonneg _)).trans
    apply f.first_info.2.1.trans
    rw [mul_comm (16*osc H)]
    exact mul_le_mul_of_nonneg_left (by linarith) hq.le
  · have hx : (X:ℝ) ≤ 2*H := by exact_mod_cast hX.le
    rw [abs_div,abs_div,abs_div,abs_mul,abs_of_pos hp,abs_of_pos hb,abs_of_pos hq,
      show |(X:ℝ)| = (X:ℝ) from abs_of_nonneg (Nat.cast_nonneg X),div_le_iff₀ hp,div_le_iff₀ hb,div_le_iff₀ hq]
    apply (mul_le_mul hl' hx (by positivity) (by positivity)).trans
    have hh := tight_room f hi htight
    change _ ≤ osc H*q*(N H i).n at hh
    linarith [mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ osc H*q),
      show 0 ≤ osc H*q*b by positivity]


end MX52
