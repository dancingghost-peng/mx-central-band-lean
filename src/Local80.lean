import Core80
open Finset Filter
noncomputable section
namespace MX80
open MX Real MX79
open ArithmeticFunction
open MX53 (tau tn)
open MX76 (U Env slack76 environs)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
variable {H X M N m n p q r g t a b l u i j d : ℕ}
variable {P Q S : Finset ℕ} {G A B : ℝ} {c f : ℕ → ℝ}

theorem cost_mean (hq : 0<q) (hd : 0<d) (p r : ℕ) :
    localMean q d p r = mark q d p r / (q.lcm d:ℝ) -
    ((q*d).totient:ℝ)/(↑(q*d):ℝ)* MX79.inv q * MX79.inv d := by
  have ht : ((q.gcd d).totient:ℝ) * (q*d).totient =
      (q.totient:ℝ) * d.totient * q.gcd d := by
    exact_mod_cast Nat.totient_gcd_mul_totient_mul q d
  have hl : (q.gcd d:ℝ) * q.lcm d = (q:ℝ)*d := by
    exact_mod_cast Nat.gcd_mul_lcm q d
  have hq' := Nat.totient_pos.mpr hq
  have hd' := Nat.totient_pos.mpr hd
  have hL := Nat.lcm_pos hq hd
  have hh : MX79.dens q d * (q.gcd d).totient * MX79.inv q * MX79.inv d =
      1 / (q.lcm d:ℝ) := by
    unfold MX79.dens MX79.inv
    field_simp
    linear_combination (q.lcm d:ℝ) * ht + (q.totient:ℝ)*d.totient * hl
  rw [localMean,delta, show (↑(q*d):ℝ) = (q:ℝ)*d by simp]
  change _ = mark q d p r / _ - MX79.dens q d * _ * _
  rw [div_eq_mul_one_div,←hh]
  unfold mark
  ring

theorem one_rho (hp : p.Coprime q) (X m : ℕ) :
    (if m*p ≡ X [MOD q] then (1:ℝ) else 0) =
      rho X p q m + unit q m * MX79.inv q := by
  simp only [rho,residue,unit,MX79.inv]
  change (if m*p % q = X%q then (1:ℝ) else 0) = _
  split_ifs <;> first | ring1 | grind [Nat.coprime_mul_iff_left]

theorem split_loss (hq : 0<q) (hd : 0<d) (hp : p.Coprime q) (hr : r.Coprime d)
    (X m : ℕ) :
    loss X q d p r m = -(mixed X p q d m * MX79.inv d) -
      mixed X r d q m * MX79.inv q - diffU (q*d) m * MX79.inv q * MX79.inv d := by
  have hu : unit (q*d) m = unit q m * unit d m := by
    unfold unit
    split_ifs <;> first | norm_num1; done | grind [Nat.coprime_mul_iff_right]
  have hj : joint X q d p r m =
      (rho X p q m + unit q m * MX79.inv q)*(rho X r d m + unit d m * MX79.inv d) := by
    rw [←one_rho hp,←one_rho hr]
    unfold joint
    split_ifs <;> first | norm_num1; done | grind [simultaneous]
  rw [loss,cost_mean hq hd,pulse,hj,diffU,hu]
  unfold mixed rho testPair
  ring

end MX80

