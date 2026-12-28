import Block59
open Finset Filter
noncomputable section
namespace MX59
open MX MX18 MX19 MX19.Estimate MX19.Estimate.Spec MX58
open scoped FourierTransform ContDiff Classical SchwartzMap
open Real MeasureTheory FourierTransform
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 18000

variable {H : ℕ} {δ T J g Q U X Z Z₀ F Y G A B C L α : ℝ}

theorem band_card {D : Finset ℕ} (h : Band D Z) : (D.card:ℝ) ≤ 2*Z := by
  have hu : D ⊆ Icc 1 ⌊2*Z⌋₊ := fun d hd =>
    mem_Icc.mpr ⟨h.pos _ hd,Nat.le_floor (h.2 d hd).2⟩
  have hm := card_le_card hu
  simp only [Nat.card_Icc,Nat.add_sub_cancel] at hm
  exact (Nat.cast_le.mpr hm).trans (Nat.floor_le (by have := h.1;positivity))

theorem div_bound {m n : ℕ} (hn : 0 < n) : ((m/n:ℕ):ℝ) ≤ (m:ℝ)/n := by
  rw [le_div_iff₀ (by positivity)]
  exact_mod_cast Nat.div_mul_le_self m n

theorem bills {D : Finset ℕ} {n b k z : ℕ} (hs : Band D Z) (hu : U = n)
    (hU : 1 ≤ U) (hJ : 0 < J) (hg : 1 ≤ g) (hT : 1 ≤ T)
    (hz : (z:ℝ) ≤ 4*Z) (hb : 0 < b) (hk : J ≤ k*g)
    (he : Z₀ = U*J/g) (h₁ : g ≤ T*J) (h₂ : U^2 ≤ T*J) :
    detBill D b k n z ≤ 20*T^2*g*Z ∧
    detBill D b k n z ≤ 72*T*g*(U+U^2*(Z/Z₀)) := by
  have hG := zero_lt_one.trans_le hg
  have h := zero_lt_one.trans_le hU
  have ht := zero_lt_one.trans_le hT
  have hZ := hs.1
  have hn : 0 < k := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at hk;linarith
  have ha : 0 ≤ lineR k n := by unfold lineR;positivity
  have hw : U ≤ T*J := by nlinarith
  have hr : lineR k n ≤ 2*U*g/J+1 := by
    unfold lineR
    rw [Nat.cast_add,Nat.cast_one]
    refine add_le_add ?_ le_rfl
    apply (div_bound hn).trans
    rw [Nat.cast_mul,Nat.cast_ofNat,←hu,div_le_div_iff₀ (by positivity) hJ]
    nlinarith [mul_le_mul_of_nonneg_left hk h.le]
  have h₃ : lineR k n ≤ 3*T*g := by
    apply hr.trans
    rw [div_add_one hJ.ne',div_le_iff₀ hJ]
    nlinarith [mul_le_mul_of_nonneg_right hw hG.le,one_le_mul_of_one_le_of_one_le hT hg,
      mul_le_mul_of_nonneg_right (one_le_mul_of_one_le_of_one_le hT hg) hJ.le]
  constructor
  · have hh : lineR k n^2 ≤ 10*T^2*g := by
      apply (pow_le_pow_left₀ ha hr 2).trans
      have he' : (2*U*g/J)^2 ≤ 4*T^2*g := by
        rw [div_pow,div_le_iff₀ (by positivity)]
        have hl := mul_le_mul (mul_le_mul_of_nonneg_left h₂ hG.le) h₁ hG.le (by positivity)
        linarith only [hl]
      nlinarith [one_le_mul_of_one_le_of_one_le (one_le_pow₀ hT (n:=2)) hg,
        sq_nonneg (2*U*g/J-1)]
    apply (min_le_left ..).trans
    exact (mul_le_mul (band_card hs) hh (sq_nonneg _) (by positivity)).trans (le_of_eq (by ring))
  · have hy : (((2*z)/(b*k):ℕ):ℝ) ≤ 8*Z*g/J := by
      apply (div_bound (Nat.mul_pos hb hn)).trans
      rw [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_mul,div_le_div_iff₀ (by positivity) hJ]
      have hj : J ≤ (b:ℝ)*k*g := by
        apply hk.trans
        have : (1:ℝ) ≤ b := by exact_mod_cast hb
        gcongr
        exact le_mul_of_one_le_left (by positivity) this
      linarith only [mul_le_mul_of_nonneg_right hz hJ.le,mul_le_mul_of_nonneg_left hj hZ.le]
    apply (min_le_right ..).trans
    rw [Nat.cast_mul,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,Nat.cast_add,Nat.cast_one,←hu]
    have hq : 2*U+1 ≤ 3*U := by linarith
    apply le_trans (b:=3*T*g*(3*U*(8*Z*g/J+1)))
    · gcongr
    rw [he]
    field_simp
    nlinarith [show 0 ≤ T*g*J*U by positivity]

end MX59
