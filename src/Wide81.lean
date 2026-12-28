import Edge80
import Width80
open Finset Filter
noncomputable section
namespace MX81
open MX Real MX79
open MX80
open scoped FourierTransform ComplexConjugate
open MX53 (tau tn)
open MX76 (Env slack76 environs)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
variable {H X M N m n p q r g t a b k s w v l u i j d : ℕ}
variable {P Q S : Finset ℕ} {G A B U : ℝ} {c f : ℕ → ℝ}

open MX19 (freqTerm highFee)
theorem wide_packet (T : MX18.Test) (hl : 0<l) (z : ℕ)
    {R U W : ℝ} (hw : R≤W) (hr : 0<R) (hu : 0<U) (hv : U ≤ 1) (m : ℕ) :
    ‖(∑' i : ℤ, dual T l z i) - packet T l z W‖ ≤
      highFee T l R m * Z + highFee T 1 U m * Z := by
  have h := osc_tail T hl z hr m (hz W) (fun i hi =>
    hw.trans (not_le.mp (mt (mem_hz W i).mpr hi)).le)
  have h' := osc_tail T (by decide : 0<(1:ℕ)) 0 hu m {0} (by
    intro i hi
    rw [mem_singleton] at hi
    apply hv.trans
    rw [←Int.cast_abs]
    exact_mod_cast (show (1:ℤ) ≤ |i| by have := abs_pos.mpr hi;omega))
  rw [Nat.cast_one,Nat.cast_zero,sum_singleton] at h'
  rw [finite_split T l z (hr.trans_le hw)] at h
  have hs := (MX19.progression T (show (0:ℝ)<l by positivity) z).1
  have ht := (MX19.progression T (by norm_num : (0:ℝ)<1) 0).1
  have hi : ‖(l:ℂ)⁻¹‖ ≤ 1 := by
    rw [norm_inv,Complex.norm_natCast]
    exact inv_le_one_of_one_le₀ (by exact_mod_cast hl)
  have hb := (norm_mul_le (l:ℂ)⁻¹ _).trans ((mul_le_of_le_one_left
    (norm_nonneg _) hi).trans h')
  simp only [dual,packet,hs.tsum_sub (ht.mul_left (l:ℂ)⁻¹),tsum_mul_left]
  refine le_trans ?_ ((norm_sub_le _ _).trans (add_le_add h hb))
  apply le_of_eq
  congr 1
  ring

theorem wide_real (H : ℕ) (hm : 0<M) (hl : 0<l) (z : ℕ)
    {R U W : ℝ} (hw : R≤W) (hr : 0<R) (hu : 0<U) (hv : U ≤ 1) (m : ℕ) :
    |MX80.line H M l z - (l:ℝ)⁻¹*MX80.line H M 1 0 - (packet (MX79.test H M hm) l z W).re| ≤
      highFee (MX79.test H M hm) l R m * Z + highFee (MX79.test H M hm) 1 U m * Z := by
  have h := wide_packet (MX79.test H M hm) hl z hw hr hu hv m
  rw [←dual_line H hm hl z] at h
  exact (Complex.abs_re_le_norm _).trans h
end MX81

