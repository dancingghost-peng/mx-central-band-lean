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


theorem lift_pos {c : ℕ} (hc : 0 < c) (a : ℤ) :
    ∃ x : ℕ, 0 < x ∧ ∃ t : ℤ, (x:ℤ) = a+c*t := by
  have hh : 0 < (c:ℤ) := by exact_mod_cast hc
  have h := Int.emod_nonneg a hh.ne'
  refine ⟨(a % (c:ℤ)).toNat+c,by omega,1-a/c,?_⟩
  rw [Nat.cast_add,Int.toNat_of_nonneg h,Int.emod_def]
  ring

theorem translate {a b : ℤ} {x y c : ℕ} (hc : 0 < c) {t u : ℤ}
    (hx : (x:ℤ) = a+c*t) (hy : (y:ℤ) = b+c*u) :
    signedKl a b c = klSigned 1 x y c := by
  have ht : (x:ℝ) = a+c*t := by exact_mod_cast hx
  have hu : (y:ℝ) = b+c*u := by exact_mod_cast hy
  apply sum_congr rfl
  intro z _
  let w := invK c z
  have h : (𝐞 (((t:ℝ)*z+u*w)):ℂ) = 1 := by
    rw [integral_char]
    exact ⟨t*z+u*(Nat.gcdA z c),by push_cast; rfl⟩
  rw [Int.cast_one,one_mul,ht,hu,show (((a:ℝ)+c*t)*z+(b+c*u)*invK c z)/c =
    (a*z+b*invK c z)/c + ((t:ℝ)*z+u*w) by unfold w;field_simp;ring,
    AddChar.map_add_eq_mul,Circle.coe_mul,h,mul_one]

theorem signed_weil (w : Weil42) {c : ℕ} (hc : 0 < c) (a b : ℤ) :
    ‖signedKl a b c‖ ≤ c.divisors.card * Real.sqrt c * (c.gcd b.natAbs:ℝ) := by
  obtain ⟨x,hx,t,ht⟩ := lift_pos hc a
  obtain ⟨y,hy,u,hu⟩ := lift_pos hc b
  rw [translate hc ht hu]
  apply (w x y c hx hy hc).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  let k := c.gcd (x.gcd y)
  have kd : k ∣ c := Nat.gcd_dvd_left _ _
  have ky : k ∣ y := dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)
  have kb : k ∣ b.natAbs := by
    rw [←Int.natAbs_natCast (n:=k),Int.natAbs_dvd_natAbs,show b = (y:ℤ)-c*u by linarith]
    exact dvd_sub (by exact_mod_cast ky) (dvd_mul_of_dvd_left (by exact_mod_cast kd) _)
  have hk := Nat.le_of_dvd (Nat.gcd_pos_of_pos_left b.natAbs hc) (Nat.dvd_gcd kd kb)
  have hp : (1:ℝ) ≤ k := by exact_mod_cast Nat.pos_of_dvd_of_pos kd hc
  apply le_trans (b:=(k:ℝ)) _ (Nat.cast_le.mpr hk)
  rw [Real.sqrt_le_left (by positivity)]
  exact le_self_pow₀ hp (by decide)

end MX51
