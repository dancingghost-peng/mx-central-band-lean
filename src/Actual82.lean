import After82
import Shape82
open Finset Filter
noncomputable section
namespace MX82
open MX Real MX79
open MX80 MX81
open MeasureTheory
open scoped FourierTransform ComplexConjugate
open MX53 (tau tn)
open MX76 (Env slack76 environs)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
variable {H X M N m n p q r g t a b k s w v l u i j d : ℕ}
variable {P Q S : Finset ℕ} {G A B U : ℝ} {c f : ℕ → ℝ}

def mix (X N : ℕ) (Q T J : ℝ) :=
  (X:ℝ)^theta*(38*Q^2*(N:ℝ)^8*T)*J +
    (8*Q^3*(N:ℝ)^5*T + 2*Q^2*(N:ℝ)^6*T)

theorem top_ok (h : Stage H B) (hx : X<2*H) :
    (X:ℝ) ≤ 2 * top H B ^2 := by
  have hh : (X:ℝ) ≤ 2*H := by exact_mod_cast hx.le
  rw [top,mul_pow,←Real.rpow_mul_natCast (by positivity),
    show (1:ℝ)/2*↑(2:ℕ)=1 by norm_num,Real.rpow_one]
  exact hh.trans (mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by positivity)
    (one_le_pow₀ (oneV h))) (by norm_num))

theorem mix_bound (h : Stage H B) (hm : margin H B) (hx : X<2*H)
    (hn : 2≤N) (hu : 0≤U) {z : Block} (hz : z∈inputs H B)
    (j : Index) (J : Finset ℕ) (hj : ∑ m ∈ J, tau m ≤ A) :
    raw X N (C82 z) (D82 z) (Y82 N U) (rate N j.2.1) (rate N j.2.2) U J ≤
    mix X N (top H B) (stretch N U) A * weightCost N U := by
  obtain ⟨hd,hd',hc,hc'⟩ := scales_final h hm hz
  obtain ⟨hr,hr'⟩ := rate_range hn j.2.1
  obtain ⟨hs,hs'⟩ := rate_range hn j.2.2
  have hh := stretch_one N hu
  have ho : 1 ≤ (N:ℝ) := by exact_mod_cast show 1≤N by omega
  have ha := mid (hd.trans hd') ho hh (top_ok h hx) hc hc' hd hd' hr hr' hs hs'
  have hb := tail (hd.trans hd') ho hh hc hc' hd hd' hr hr' hs hs'
  have hq := hd.trans hd'
  have hp : 0 ≤ ∑ m ∈ J, tau m := sum_nonneg fun m _ => tn m
  exact mul_le_mul_of_nonneg_right (add_le_add
    (mul_le_mul (mul_le_mul_of_nonneg_left ha (by positivity : 0≤(X:ℝ)^theta))
      hj hp (by positivity)) hb) (weightCost_pos _ hu)

end MX82

