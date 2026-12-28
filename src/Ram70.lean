import Final70
open Finset Filter
noncomputable section
namespace MX70
open MX MX66 MX66G MX66J
open MX48 (Qs)
open scoped FourierTransform Classical
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
variable {H d X q n k j c L : ℕ} {s : MX66.Scene} {r : ℤ}

open MX18 MX19 MX19.Estimate MX49 Real
variable {i : Shape} {F : Finset UVJ} {h : ℤ}

theorem qprice (f : MX66G.Frame H i d) (dv : MX50.Divs H)
    (hq : q ∈ MX69.modSet X d) : 1/(q.totient:ℝ) ≤ 2*MX50.T H/(Qs d).n := by
  obtain ⟨l,r⟩ := mem_Icc.mp (mem_filter.mp hq).1
  have := f.location.1
  have hp : 0 < q := by omega
  have hf := Nat.totient_pos.mpr hp
  have he : q ≤ q.divisors.card*q.totient := by
    calc
      _ = ∑ d ∈ q.divisors, d.totient := (Nat.sum_totient _).symm
      _ ≤ ∑ _ ∈ q.divisors, q.totient := sum_le_sum fun d hd =>
        Nat.le_of_dvd hf (Nat.totient_dvd_of_dvd (Nat.dvd_of_mem_divisors hd))
      _ = _ := by rw [sum_const,smul_eq_mul]
  have ht : q ≤ H^8 := by
    apply (r.trans (Nat.mul_le_mul_left 5 (qtop f))).trans
    rw [pow_succ]
    exact Nat.mul_le_mul_right H ((show 5 ≤ 4^7 by decide).trans (Nat.pow_le_pow_left f.big _))
  have hQ := (Qs d).pos
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,mul_assoc]
  have hh : (Qs d).n ≤ 2*q := by omega
  exact le_trans (by exact_mod_cast (hh.trans (Nat.mul_le_mul_left 2 he)) :
    ((Qs d).n:ℝ) ≤ 2*(q.divisors.card*(q.totient:ℝ))) (by gcongr;exact dv _ ht)

theorem av_price (f : MX66G.Frame H i d) (dv : MX50.Divs H) (hF : F.card ≤ i.n.n)
    (hq : q ∈ MX69.modSet X d) {v : ℕ} (hv : q ∣ v) (hp : 0 < v) :
    ‖(MX69.B0 F q:ℂ)/v.totient‖ ≤ i.n.n*(2*MX50.T H/(Qs d).n) := by
  have hm := mean_le F q 1
  simp only [Nat.totient_one,Nat.cast_one,div_one] at hm
  have ht := Nat.le_of_dvd (Nat.totient_pos.mpr hp) (Nat.totient_dvd_of_dvd hv)
  have := (mem_Icc.mp (mem_filter.mp hq).1).1
  have := f.location.1
  have hq' : 0 < q := by omega
  have hqt := Nat.totient_pos.mpr hq'
  rw [norm_div,Complex.norm_natCast,div_eq_mul_one_div]
  apply mul_le_mul (hm.trans (by exact_mod_cast hF)) _ (by positivity) (by positivity)
  exact (one_div_le_one_div_of_le (by positivity) (Nat.cast_le.mpr ht)).trans (qprice f dv hq)

def fee (H : ℕ) (i : Shape) (d : ℕ) :=
  ((i.n.n:ℝ)*(2*MX50.T H/(Qs d).n))^2*(10*(i.m.n:ℝ)/(Qs d).n)

theorem ram (f : MX66G.Frame H i d) (dv : MX50.Divs H) (hF : F.card ≤ i.n.n)
    (hq : q ∈ MX69.modSet X d) (hc : 0 < c) (h : ℤ) :
    ‖((Qs d).val q:ℂ) * ((MX69.B0 F q:ℂ)/(c*q).totient) *
      ((MX69.B0 F q:ℂ)/q.totient) * MX69.unitTrace q (atom i d X h q)‖ ≤
    fee H i d * ‖signedKl (h*X) 0 q‖ := by
  have he := (mem_Icc.mp (mem_filter.mp hq).1).1
  have := f.location.1
  have hq' : 1 < q := by omega
  have hp : 0 < q := by omega
  have ht := (Qs d).pos
  have ht' : 0 ≤ MX50.T H := by unfold MX50.T;positivity
  unfold MX69.unitTrace atom
  rw [MX54.const_sum hq',←mul_assoc,fee,norm_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  rw [norm_mul,norm_mul,norm_mul,sq]
  apply mul_le_mul _ _ (norm_nonneg _) (by positivity)
  · apply mul_le_mul _ (av_price f dv hF hq dvd_rfl hp) (norm_nonneg _) (by positivity)
    exact (mul_le_of_le_one_left (norm_nonneg _) (MX50.shape_le ..)).trans
      (av_price f dv hF hq (dvd_mul_left q c) (Nat.mul_pos hc hp))
  rw [norm_mul,norm_inv,Complex.norm_real,Real.norm_of_nonneg (Nat.cast_nonneg _),
    MX49.scaling,norm_mul,Complex.norm_natCast,←div_eq_inv_mul]
  apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (MX50.g_le _) (Nat.cast_nonneg _))
    (Nat.cast_nonneg q)).trans
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hv : ((Qs d).n:ℝ) ≤ 2*q := by exact_mod_cast (show (Qs d).n ≤ 2*q by omega)
  linarith [mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg (α:=ℝ) i.m.n)]
end MX70
