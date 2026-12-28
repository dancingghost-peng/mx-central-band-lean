import Beta74
open Finset Filter
noncomputable section
namespace MX74
open MX MX19 MX19.Estimate MX73.Shift
open MX54 (nearInt)
open Real
open scoped FourierTransform Classical ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 20000
variable {H d X M N p r h k U V w T : ℕ} {P : Finset ℕ}

open MX19.Estimate.Spec
variable {A : Finset ℕ} {α β : ℕ → ℂ}
theorem raw_bound (hd : 0 < d) (hr : 0 < r) (M N : ℕ) :
    M*(28*MX53.B*MX73.Shift.T M N d*(5/(r:ℝ)+d/(N:ℝ))) ≤
      2818572288 * size M N d r ^ 2 := by
  have h1 := hlo hd hr
  have h2 := (sq_lb M N d r).1
  have h3 := (sq_lb M N d r).2
  have ha : 5/(r:ℝ)+d/(N:ℝ) ≤ 6 * eps M N d r ^2 := by
    rw [show 5/(r:ℝ)=5*(1/r) by ring]
    linarith only [h2,h3]
  have he : (M:ℝ)*(28*MX53.B*MX73.Shift.T M N d) =
      469762048 * base M N d ^ 2 := by
    unfold MX53.B MX73.Shift.T base
    ring
  rw [←mul_assoc,he]
  apply (mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ 469762048 * base M N d ^ 2)).trans
  apply le_trans (le_mul_of_one_le_right (by positivity) (show 1 ≤ height d r ^ 2 from one_le_pow₀ h1))
  exact le_of_eq (by unfold size;ring)

theorem unit_bound (hd : 0 < d) (hr : 0 < r) (M N : ℕ) :
    16*(M:ℝ)*N/((d.totient:ℝ)*r) ≤ 32 * size M N d r := by
  have hp := Nat.totient_pos.mpr hd
  have h1 := (phi hd).trans (mul_le_mul_of_nonneg_left (height_le hd hr) (by norm_num))
  have h2 : 1/(r:ℝ) ≤ eps M N d r := by
    have hh : 1/(r:ℝ) ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by rw [one_mul];exact_mod_cast hr)
    have hh' : 1/(r:ℝ) ≤ √(1/(r:ℝ)) := Real.le_sqrt (by positivity) (by positivity) |>.mpr
      (by rw [sq]; exact mul_le_of_le_one_right (by positivity) hh)
    exact hh'.trans (le_trans (le_add_of_nonneg_right (Real.sqrt_nonneg _))
      (le_add_of_nonneg_right (Real.sqrt_nonneg _)))
  have hu := zero_lt_one.trans_le (hlo hd hr)
  calc
    _ = 16 * base M N d * ((d:ℝ)/d.totient * (1/(r:ℝ))) := by
      unfold base;field_simp
    _ ≤ 16 * base M N d * (2 * height d r * eps M N d r) :=
      mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 (by positivity) (by positivity))
        (by unfold base;positivity)
    _ = _ := by unfold size;ring

theorem local74 (W : Weil42) (a : MX53.Room H) (b : Block H M N A)
    (hd : 0 < d) (hm : d ≤ M) (hn : d ≤ N) (hr : 0 < r) (hl : d*(2*r) ≤ M*N)
    (hp : P ⊆ Icc r (2*r)) (hx : ∀ p ∈ P, X.Coprime (d*p)) (hc : X.Coprime d)
    (hu : units H d P) (hs : small d r)
    (ha : ∀ n ∈ A, ‖α n‖ ≤ 1) (hb : ∀ m ∈ Icc M (2*M), ‖β m‖ ≤ 1)
    (hh : clear H M β) :
    (∑ p ∈ P, ‖inc M A α β X d p‖) ≤ 80032 * size M N d r := by
  obtain ⟨z,hz,he⟩ := centered73 a b hd hn hr hl hp hx hc hu ha hb hh
  have ar : Range d r P := ⟨hr,hp,fun p h => (hu p h).1,fun p h =>
    (hu p h).1.coprime_iff_not_dvd.mpr (hu p h).2.2⟩
  have hb' := energy74 W hd hm hn hc ar hz
  have ht := (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hb'
    (by positivity : 0 ≤ 6*N^2/(d:ℝ)))).trans (root_energy hd hm hn hr hs)
  apply he.trans
  rw [show 80032 * size M N d r = 80000 * size M N d r + 32 * size M N d r by ring]
  apply add_le_add _ (unit_bound hd hr M N)
  have := size0 hd hr M N
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  linarith only [raw_bound hd hr M N,ht,sq_nonneg (size M N d r)]

end MX74
