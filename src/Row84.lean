import Front84
import Base84

open Finset Filter
noncomputable section
namespace MX84
open MX MX18 MX19 MX19.Estimate MX48 MX49 MX50 MX53 MX54
open scoped FourierTransform ContDiff Classical
open Real MX52 MX52A
set_option autoImplicit false
set_option maxHeartbeats 6800000
set_option maxRecDepth 22000
variable {H W X d v l : ℕ} {i : Ax × Bool} {hw : 0 < W} {κ : Key}

variable {q : ℕ}
theorem one_row (c : Ctx84 H i d X) {x y : Two} (hx : x ∈ (cell H X i.1 i.2 l hw κ).image inn)
    (hy : y ∈ (cell H X i.1 i.2 l hw κ).image inn) {h : ℤ} (hh : h ∈ modes84 H i d) :
    ‖∑ q ∈ block (Qs d).n, row (Qs d) (ms i.1) (times y) (times x) X h q‖ ≤ onePair84 H i d := by
  obtain ⟨f⟩ := c.geom
  have hn := in_size f c.ok hx
  have hm := in_size f c.ok hy
  have hc := (live_large hx).2
  have z : (times x).Coprime (-h*(X:ℤ)).natAbs := by
    rw [Int.natAbs_mul,Int.natAbs_neg,Int.natAbs_natCast]
    exact Nat.coprime_mul_iff_right.mpr ⟨short_cp (live_large hx).1 hc.2 (mode84 hh).1
      ((mode84 hh).2.trans f.first_info.2.2.2.1),hc.1⟩
  have ht : B ≤ T H := by
    have hL := c.ok.mul
    apply le_trans _ c.ok.drift
    have hb := MX53.bp
    exact le_trans (by nlinarith : B ≤ logScale H) (le_self_pow₀ c.ok.oneL (by decide))
  have hs := all_scales f c.ok
  have hu : (1+log ↑(5*(Qs d).n))^2 ≤ T H :=
    (log_room c.ok (show 5*(Qs d).n ≤ 25*H by omega)).trans
      ((pow_le_pow_right₀ c.ok.oneL (by decide : 4 ≤ 400)).trans c.ok.drift)
  have he := weighted c.weil (c.ready _ _ (Qs d).pos hn.1 hn.2.2) hn.1 (Qs d).pos z
    ((few_inner f.room f.vol hx).trans ht) (Nat.zero_lt_one.trans (live_large hy).1) ((few_inner f.room f.vol hy).trans ht)
    hu (actual_test f c.fine c.reg c.hi hx (mode84 hh).2)
  have hr (q : ℕ) (h₁ : q ∈ block (Qs d).n) :=
    row_identity (Qs d) (ms i.1) f.qmin (digits f h₁).1
      ((digits f h₁).2.2.trans_lt hn.1) (times y) X h
  rw [sum_congr rfl hr,←mul_sum,norm_mul,norm_div,norm_pow,Complex.norm_natCast,Complex.norm_natCast]
  unfold onePair84
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply he.trans
  have hT := tlarge c.ok
  gcongr
  exact_mod_cast hn.2.1

theorem row_cost (f : Geom84 H i d) (a : Room H) (hs : Divs H) (hq : q ∈ block (Qs d).n)
    (h : ℤ) :
    ‖square (Qs d) (ms i.1) (cell H X i.1 i.2 l hw κ) X h q‖ ≤
    mid84 H i d^2*(10*(ms i.1).n/(Qs d).n)*‖signedKl (h*X) 0 q‖ := by
  have hu := digits f hq
  have hp : 0 < q := by omega
  have ht := (Qs d).pos
  rw [square,const_sum hu.1,norm_mul,norm_mul,norm_pow,norm_mul,←mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply mul_le_mul _ _ (norm_nonneg _) (sq_nonneg _)
  · apply (mul_le_of_le_one_left (by positivity) (shape_le (Qs d) q)).trans
    exact pow_le_pow_left₀ (norm_nonneg _) (center_le f a hs hq) _
  rw [norm_mul,norm_inv,Complex.norm_real,Real.norm_of_nonneg (Nat.cast_nonneg _),
    MX49.scaling,norm_mul,Complex.norm_natCast,←div_eq_inv_mul]
  apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (g_le _) (Nat.cast_nonneg _))
    (Nat.cast_nonneg q)).trans
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hv : ((Qs d).n:ℝ) ≤ 2*q := by exact_mod_cast hu.2.1
  linarith [mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg (α:=ℝ) (ms i.1).n)]

theorem cross_cost (c : Ctx84 H i d X) {h : ℤ} (hh : h ∈ modes84 H i d) :
    ‖∑ q ∈ block (Qs d).n, linear (Qs d) (ms i.1) (cell H X i.1 i.2 l hw κ) X h q‖ ≤ cross84 H i d := by
  obtain ⟨f⟩ := c.geom
  let C := cell H X i.1 i.2 l hw κ
  let A := C.image inn
  have hc : (A.card:ℝ) ≤ mass84 H i := pair_count f
  have he : 0 ≤ onePair84 H i d := by unfold onePair84 T;positivity
  have hp : 0 ≤ mass84 H i := by unfold mass84 B;positivity
  have hs (q : ℕ) (hq : q ∈ block (Qs d).n) :=
    linear_pair (Qs d) (ms i.1) C X h (Nat.zero_lt_one.trans (digits f hq).1)
  change ‖∑ q ∈ block (Qs d).n, linear (Qs d) (ms i.1) C X h q‖ ≤ _
  rw [sum_congr rfl hs,sum_comm]
  apply (norm_sum_le _ _).trans
  unfold cross84
  apply le_trans _ (mul_le_mul_of_nonneg_right hc (mul_nonneg hp he))
  rw [←nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro x hx
  rw [sum_comm]
  apply (norm_sum_le _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right hc he)
  rw [←nsmul_eq_mul,←sum_const]
  exact sum_le_sum fun y hy => one_row c hx hy hh

theorem constant_cost (c : Ctx84 H i d X) {h : ℤ} (hh : h ∈ modes84 H i d) :
    ‖∑ q ∈ block (Qs d).n, square (Qs d) (ms i.1) (cell H X i.1 i.2 l hw κ) X h q‖ ≤
      billK84 H i d := by
  obtain ⟨f⟩ := c.geom
  have hx := c.lo
  have hX := c.hi
  have hb := f.big
  have hu : h.natAbs ≤ H := by
    have ht := f.first_info.2.2.2.2
    have hm := (mode84 hh).2
    have hj : MX83.jBase i.1 ≤ H := (Nat.le_mul_of_pos_left _ (kp i.1 i.2)).trans
      ((Nat.le_mul_of_pos_left _ (mp i.1)).trans f.vol)
    omega
  have hz : 0 < (h*X).natAbs := by
    rw [Int.natAbs_mul,Int.natAbs_natCast]
    exact Nat.mul_pos (mode84 hh).1 (by omega)
  have hv : (h*X).natAbs ≤ H^8 := by
    rw [Int.natAbs_mul,Int.natAbs_natCast]
    exact (Nat.mul_le_mul hu hX.le).trans ((show H*(2*H) ≤ H^3 by
      nlinarith [Nat.mul_le_mul_right (H^2) hb]).trans (Nat.pow_le_pow_right (by omega) (by decide)))
  have hq (q : ℕ) (hq : q ∈ block (Qs d).n) : 0 < q ∧ q ≤ 5*(Qs d).n :=
    ⟨Nat.zero_lt_one.trans (digits f hq).1,(digits f hq).2.2⟩
  have he := ram_any _ hq (by decide : 0 < 1) hz
  simp only [mul_one,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] at he
  apply (norm_sum_le _ _).trans
  apply (sum_le_sum (fun q hq => row_cost (X:=X) (hw:=hw) (κ:=κ) (l:=l) f c.ok c.divs hq h)).trans
  rw [←mul_sum,billK84]
  have := (Qs d).pos
  exact mul_le_mul_of_nonneg_left (he.trans (mul_le_mul_of_nonneg_left (c.divs _ hv)
    (by positivity : 0 ≤ 5*((Qs d).n:ℝ)))) (by positivity)

end MX84

