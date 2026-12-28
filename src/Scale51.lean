import End50
open Finset Filter
noncomputable section
namespace MX51
open MX MX18 MX19 MX19.Estimate MX48 MX49
open scoped FourierTransform ContDiff Classical
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 18000
open Real MX19.Estimate.Spec MX50
variable {H i X d R U j v : ℕ} {r : ℤ} {e : ℤ × ℕ}


theorem room (f : Frame H i d) :
    (firstCut H i d:ℝ) * H ≤ T H*(Qs d).n*(N H i).n := by
  have hh := f.h
  have h := zero_lt_one.trans hh
  have hq := (Qs d).pos
  have hj := f.jp
  have hk := (K H i).pos
  have hu := f.first_info.1
  have hn : ((N H i).n:ℝ) = (K H i).n*(J H i:ℝ) := by rw [←Nat.cast_mul]; rfl
  rw [hn,T,←logb_le_logb hh (by positivity) (by positivity)]
  simp (disch := positivity) only [logb_mul,logb_rpow h hh.ne',logb_self_eq_one hh]
  have := f.first_info.2.2.1
  have := f.Kl
  have := f.Jl
  have := f.q.1
  unfold ε at *
  linarith

theorem params (f : Frame H i d) (a : Axes H i X j) (hX : X < 2*H)
    {k : ℕ} (hk : k ∈ ks H i r) {l : ℤ} (hl : l.natAbs ≤ firstCut H i d) :
    let q := ((Qs d).n:ℝ)
    let b := (k:ℝ)*j
    |b/(N H i).n| ≤ 16 ∧
    |((M H i).n*l/q)/T H| ≤ 16 ∧ |(l*X/q/b)/T H| ≤ 16 := by
  intro q b
  have ht := t_one f
  have hp : 0 < T H := by linarith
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
  · have hα : (H:ℝ)^α ≤ T H := Real.rpow_le_rpow_of_exponent_le f.h.le
      (by unfold α;norm_num)
    rw [abs_div,abs_div,abs_mul,abs_of_pos hp,abs_of_pos hq,abs_of_nonneg (Nat.cast_nonneg _),
      div_le_iff₀ hp,div_le_iff₀ hq,mul_comm ((M H i).n:ℝ)]
    apply (mul_le_mul_of_nonneg_right hl' (Nat.cast_nonneg _)).trans
    apply f.first_info.2.1.trans
    rw [mul_comm (16*T H)]
    exact mul_le_mul_of_nonneg_left (by linarith) hq.le
  · have hx : (X:ℝ) ≤ 2*H := by exact_mod_cast hX.le
    rw [abs_div,abs_div,abs_div,abs_mul,abs_of_pos hp,abs_of_pos hb,abs_of_pos hq,
      show |(X:ℝ)| = (X:ℝ) from abs_of_nonneg (Nat.cast_nonneg X),div_le_iff₀ hp,div_le_iff₀ hb,div_le_iff₀ hq]
    apply (mul_le_mul hl' hx (by positivity) (by positivity)).trans
    have hh := MX51.room f
    change _ ≤ T H*q*(N H i).n at hh
    linarith [mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ T H*q),
      show 0 ≤ T H*q*b by positivity]

theorem phase_r {r : ℤ} (h : r.natAbs*(Qs d).n ≤ 8*(N H i).n) :
    |(r:ℝ)*(Qs d).n/(N H i).n| ≤ 16 := by
  have hn : 0 < ((N H i).n:ℝ) := by exact_mod_cast (N H i).pos
  rw [abs_div,abs_mul,abs_of_pos hn,show |((Qs d).n:ℝ)| = ((Qs d).n:ℝ) from abs_of_nonneg (Nat.cast_nonneg _),div_le_iff₀ hn]
  rw [←Int.cast_abs,←Int.natCast_natAbs]
  exact_mod_cast h.trans (Nat.mul_le_mul_right _ (by decide : 8 ≤ 16))

end MX51
