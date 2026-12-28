import Sign74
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

variable {a b t : ℤ} {i j y : ℕ}
def ec (d : ℕ) (a : ℤ) : ℂ := 𝐞 ((a:ℝ)/d)
theorem ec_norm (d : ℕ) (a : ℤ) : ‖ec d a‖ = 1 := Circle.norm_coe _
theorem ec_add (d : ℕ) (a b : ℤ) : ec d (a+b) = ec d a * ec d b := by
  unfold ec
  rw [Int.cast_add,add_div,AddChar.map_add_eq_mul,Circle.coe_mul]
theorem ec_neg (d : ℕ) (a : ℤ) : ec d (-a) = conj (ec d a) := by
  have hh : ec d a * ec d (-a) = 1 := by rw [←ec_add,add_neg_cancel];simp [ec]
  have he : ec d a * conj (ec d a) = 1 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,ec_norm];norm_num
  exact mul_left_cancel₀ (norm_ne_zero_iff.mp (by rw [ec_norm];norm_num)) (hh.trans he.symm)

theorem ec_sub (d : ℕ) (a b : ℤ) : ec d (a-b) = ec d a * conj (ec d b) := by
  rw [sub_eq_add_neg,ec_add,ec_neg]

theorem ec_eq (hd : 0 < d) (h : a ≡ b [ZMOD d]) : ec d a = ec d b := by
  obtain ⟨k,hk⟩ := Int.modEq_iff_dvd.mp h
  have he : (b:ℝ) - a = d*k := by exact_mod_cast hk
  unfold ec
  rw [show (b:ℝ)/d = a/d + k by field_simp;linarith, MX19.character_period]

theorem bez (hi : i.Coprime d) : (i:ℤ)*Nat.gcdA i d + d*Nat.gcdB i d = 1 := by
  rw [←Nat.gcd_eq_gcd_ab,hi.gcd_eq_one];norm_num

theorem inv (hi : i.Coprime d) : (i:ℤ)*Nat.gcdA i d ≡ 1 [ZMOD d] := by
  rw [Int.modEq_iff_dvd]
  exact ⟨Nat.gcdB i d,by linarith [bez hi]⟩

theorem cancel (hi : i.Coprime d) (he : a*i ≡ b*i [ZMOD d]) :
    a ≡ b [ZMOD d] := by
  have hh (z : ℤ) : z * i * Nat.gcdA i d ≡ z [ZMOD d] := by
    simpa only [mul_assoc,mul_one] using (inv hi).mul_left z
  exact (hh a).symm.trans ((he.mul_right _).trans (hh b))

theorem inv_unique (hi : i.Coprime d) (he : a*i ≡ b [ZMOD d]) :
    a ≡ b * Nat.gcdA i d [ZMOD d] := by
  apply cancel hi
  rw [mul_assoc,mul_comm (Nat.gcdA i d)]
  exact he.trans (by simpa using ((inv hi).mul_left b).symm)

theorem castMod (he : Nat.ModEq d i j) : (i:ℤ) ≡ (j:ℤ) [ZMOD d] := by
  rw [Int.modEq_iff_dvd];exact Nat.modEq_iff_dvd.mp he

theorem inv_congr (hi : i.Coprime d) (hj : j.Coprime d) (he : Nat.ModEq d i j) :
    Nat.gcdA i d ≡ Nat.gcdA j d [ZMOD d] := by
  apply cancel hi
  rw [mul_comm _ (i:ℤ),mul_comm _ (i:ℤ)]
  exact (inv hi).trans ((inv hj).symm.trans ((castMod he).symm.mul_right _))

theorem solve_inv (hi : i.Coprime d) (he : Nat.ModEq d (y*i) X) :
    (y:ℤ) ≡ (X:ℤ)*Nat.gcdA i d [ZMOD d] := by
  apply inv_unique hi
  simpa only [Nat.cast_mul] using castMod he

theorem crt (hd : 0 < d) (hu : 0 < U) (he : U.Coprime d) (a : ℤ) :
    ec (d*U) a = ec d (a*Nat.gcdA U d) * ec U (a*Nat.gcdA d U) := by
  have hi : Nat.gcdB U d ≡ Nat.gcdA d U [ZMOD U] := by
    apply cancel he.symm
    rw [mul_comm _ (d:ℤ),mul_comm _ (d:ℤ)]
    apply Int.ModEq.trans _ (inv he.symm).symm
    rw [Int.modEq_iff_dvd]
    exact ⟨Nat.gcdA U d,by linarith [bez he]⟩
  rw [←ec_eq hu (hi.mul_left a)]
  have hb : (U:ℝ)*Nat.gcdA U d + d*Nat.gcdB U d = 1 := by exact_mod_cast bez he
  unfold ec
  rw [Nat.cast_mul,←Circle.coe_mul,←AddChar.map_add_eq_mul,Int.cast_mul,Int.cast_mul]
  congr 2
  field_simp
  linear_combination -(a:ℝ)*hb

end MX74
