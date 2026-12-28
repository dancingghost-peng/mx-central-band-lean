import Bill84
import Local84

open Finset Filter
noncomputable section
namespace MX84
open MX Real MX83
open MX19
open MX48 (Ax moduli bands band Qs low tile oriented Perm cut rough)
open MX77 (m0 breadth)
open MX55 (size)
open scoped FourierTransform ComplexConjugate Classical
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 20000
variable {H X M N m n p q r g t a b k s w v l u i j d W : ℕ}
variable {P Q S : Finset ℕ} {G A B U : ℝ}
variable {e : Ax} {y x : Four} {δ : Bool} {hw : 0<W} {κ : Key}

open MX54 (LS PrimeSW Light Local pay_zero average log_room)
open MX50 (shape_le)
open MX53 (Room freq_bound)
theorem zero84 (ls : LS) (sw : PrimeSW H) (a : Room H) (hy : Setup H t B e y)
    (hs : size3 e δ ≤ H) (hrate : logScale H^400 ≤ ratio H e δ d)
    (hx : H ≤ X) (hX : X < 2*H) (hw : 0 < W) (κ : Key) (hq : ∀ q ∈ Q, 1 < q) :
    ‖zeroMode (cover H X e δ l hw κ hq d) (ms e).test‖ ≤ price H e δ d/2 := by
  let C := cell H X e δ l hw κ
  let s := cover H X e δ l hw κ hq d
  let m := (ms e).n
  let n := (ns e δ).n
  let q := (Qs d).n
  have hm : 0 < m := (ms e).pos
  have hn : 0 < n := (ns e δ).pos
  have hp : 0 < q := (Qs d).pos
  have hmn : m*n ≤ H := hs
  have hu : n ≤ H := (Nat.le_mul_of_pos_left _ hm).trans hmn
  have hρ : (logScale H)^400 ≤ (n:ℝ)/q := hrate
  have hq' : q ≤ n := by
    exact_mod_cast (one_le_div (by positivity : 0 < (q:ℝ))).mp ((one_le_pow₀ a.oneL).trans hρ)
  have hL := a.pos
  have ht : Light C (5*n) := fun t h =>
    ⟨mem_Icc.mpr ⟨(live_large h).1.le,
      (mem_Icc.mp (inner_span h).1.1).2⟩,few_inner a hs h⟩
  have hd (v : ℕ) (hv : v ∈ Icc 1 (5*q)) : Local C v (5*n) ((logScale H)^400) := by
    have hv' := mem_Icc.mp hv
    have hh := a.big
    apply local84 hy sw a (Nat.mul_pos (by omega : 0 < X) hv'.1) _ hu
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
      apply (freq_bound (ms e) u).trans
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

end MX84

