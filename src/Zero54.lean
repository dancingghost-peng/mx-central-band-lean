import Local54
open Finset Filter
noncomputable section
namespace MX54
open MX MX18 MX19 MX19.Estimate MX48 MX49 MX50 MX53
open scoped FourierTransform ContDiff Classical
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 12000
open Real
variable {H W X i d v Z : ℕ} {hw : 0 < W} {κ : Key}

variable {Q : Finset ℕ} {hq : ∀ q ∈ Q, 1 < q}

theorem pay_zero (a : Room H) {m n q : ℝ} (hm : 0 < m) (hn : 0 < n) (hp : 0 < q)
    (hmn : m*n ≤ H) (hq : (logScale H)^400 ≤ n/q) :
    (10*m/q)*((logScale H)^4*(10*(5*q+5*n/(logScale H)^400)*(5*n*B^2))) ≤
      H*(n/q)/(logScale H)^390 / 2 := by
  let L := logScale H
  have hl : 0 < L := a.pos
  have he : 5*q+5*n/L^400 ≤ 10*n/L^400 := by
    have h₁ := (le_div_iff₀ hp).mp hq
    rw [add_div' _ _ _ (by positivity : L^400 ≠ 0),div_le_div_iff_of_pos_right (by positivity)]
    change L^400*q ≤ n at h₁
    linarith
  have hh : 10000*B^2 ≤ L^6 := by
    have h' : 2000 ≤ L^5 :=
      le_trans (by norm_num : (2000:ℝ) ≤ 512^5) (pow_le_pow_left₀ (by norm_num) a.large 5)
    rw [pow_succ]
    linarith only [mul_le_mul h' a.mul (by positivity : 0 ≤ 5*B^2) (by positivity)]
  calc
    _ ≤ 10*m/q*(L^4*(10*(10*n/L^400)*(5*n*B^2))) := by
      change 10*m/q*(L^4*(10*(5*q+5*n/L^400)*(5*n*B^2))) ≤ _
      gcongr
    _ = (m*n)*(n/q)/L^390/2*(10000*B^2/L^6) := by field_simp;ring
    _ ≤ (H:ℝ)*(n/q)/L^390/2*1 := by
      have h : 10000*B^2/L^6 ≤ 1 := (div_le_one (by positivity)).mpr hh
      gcongr
    _ = _ := mul_one _

theorem zero_bound (ls : LS) (sw : PrimeSW H) (a : Room H) (f : Frame H i d)
    (hx : H ≤ X) (hX : X < 2*H) (hw : 0 < W) (κ : Key) (hq : ∀ q ∈ Q, 1 < q) :
    ‖zeroMode (cover H i hw X κ hq d) (M H i).test‖ ≤ nearCap H i d/2 := by
  let C := cell H i hw X κ
  let s := cover H i hw X κ hq d
  let m := (M H i).n
  let n := (N H i).n
  let q := (Qs d).n
  have hm : 0 < m := (M H i).pos
  have hn : 0 < n := (N H i).pos
  have hp : 0 < q := (Qs d).pos
  have hmn : m*n ≤ H := volume f
  have hu : n ≤ H := (Nat.le_mul_of_pos_left _ hm).trans hmn
  have hρ : (logScale H)^400 ≤ (n:ℝ)/q := a.drift.trans (lower_rate f)
  have hq' : q ≤ n := by
    exact_mod_cast (one_le_div (by positivity : 0 < (q:ℝ))).mp ((one_le_pow₀ a.oneL).trans hρ)
  have hL := a.pos
  have ht : Light C (5*n) := fun t h =>
    ⟨mem_Icc.mpr ⟨(live h).1.le.trans' (by decide : 1 ≤ 1),
      (inn_info h).2.2.2.trans (by change 4*n ≤ 5*n;omega)⟩,inn_tau f h⟩
  have hd (v : ℕ) (hv : v ∈ Icc 1 (5*q)) : Local C v (5*n) ((logScale H)^400) := by
    have hv' := mem_Icc.mp hv
    have hh := a.big
    apply local_sums sw a (Nat.mul_pos (by omega : 0 < X) hv'.1) _ (by
      change 5*n ≤ 25*H;omega)
    exact (Nat.mul_le_mul hX.le (show v ≤ 5*H by omega)).trans (by nlinarith)
  have hr (u : ℕ) (h : u ∈ s.qs) : 0 < u ∧ 5*q ≤ 10*u ∧ u ≤ 5*q := by
    have hh : u ∈ Icc ((q+1)/2) (5*q) := (mem_erase.mp h).2
    have := mem_Icc.mp hh
    omega
  apply le_trans (b:=10*(m:ℝ)/q * ∑ u ∈ s.qs, ∑ y ∈ units u, (err C u y)^2)
  · rw [zeroMode,mul_sum]
    apply (norm_sum_le _ _).trans
    apply sum_le_sum
    intro u h
    rw [norm_mul,norm_mul,Complex.norm_real]
    apply mul_le_mul _ _ (norm_nonneg _) (by positivity)
    · apply (mul_le_of_le_one_left (norm_nonneg _) (show |s.ψ₀ u| ≤ 1 from
        (Real.norm_eq_abs _).symm.le.trans (by exact_mod_cast shape_le (Qs d) u))).trans
      apply (freq_bound (M H i) u).trans
      have hv := (hr u h).1
      have h₁ : (q:ℝ) ≤ 2*u := by exact_mod_cast (show q ≤ 2*u by have := hr u h;omega)
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      change 5*(m:ℝ)*q ≤ _
      linarith [mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α:=ℝ) m)]
    apply (norm_sum_le _ _).trans
    apply sum_le_sum
    intro y _
    simp [norm_pow,Complex.norm_real,C]
  apply le_trans _ (pay_zero a (by positivity) (by positivity) (by positivity)
    (by exact_mod_cast hmn : (m:ℝ)*n ≤ H) hρ)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (average ls ht (by positivity) hd hr).trans
  push_cast
  exact mul_le_mul_of_nonneg_right (by simpa using log_room a (show 5*q ≤ 25*H by omega))
    (by positivity)

end MX54
