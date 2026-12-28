import Slice58
open Finset Filter
noncomputable section
namespace MX58
open MX MX18 MX19 MX19.Estimate MX19.Estimate.Spec MX19.Family
open scoped FourierTransform ContDiff Classical
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 14000
open Real

variable {q R P A b M k s N Y B W : ℕ} {D : Finset ℕ} {Z : ℝ}

open ArithmeticFunction
variable {T K η C U : ℝ} {f : Forms q}
def cuspMass (P : ℕ) (T K η Z C U : ℝ) (D : Finset ℕ) (v : ℕ → ℂ) :=
  C^2*U^2*(drPrice T K η Z*(1+Z/P)*energy D v)

theorem shift_term (l : Level N B W P A) (a : Drappeau f T K η) (hd : Band D Z)
    (hq : 0 < q) (he : q*R=N) (o : OldVector f R M C) (hv : M ∣ R)
    (hb : b ∈ M.divisors) (hk : k ∈ Div q (smallX b A)) (v : ℕ → ℂ)
    (bound : ∀ i ∈ f.I, ∀ e ∈ A.divisors, |f.eig i e| ≤ U) :
    ∑ i ∈ f.I, ‖f.a i‖^2 *
      ‖oldCoeff q R M o.xi i b * ((moebius k:ℂ) * (f.eig i (smallX b A/k):ℂ) *
        col (dst D b A k) (lifted v b A k) (f.eig i))‖^2 ≤
      cuspMass P T K η Z C U D v := by
  have hp := Nat.pos_of_mem_divisors hb
  have hk' := (mem_filter.mp hk).1
  have hh := Nat.pos_of_mem_divisors hk'
  have hx : smallX b A ∣ A := Nat.div_dvd_of_dvd (Nat.gcd_dvd_right b A)
  have hm := Nat.mem_divisors.mpr ((And.intro
    ((Nat.div_dvd_of_dvd (Nat.mem_divisors.mp hk').1).trans hx) l.ha.ne'))
  have hr : 0 < R := Nat.pos_of_mul_pos_left (he.symm ▸ l.hn : 0 < q*R)
  apply le_trans _ (mul_le_mul_of_nonneg_left (paid_slice l a hd hq he
    ((Nat.mem_divisors.mp hb).1.trans hv) hp hh v) (by positivity : 0 ≤ C^2*U^2))
  rw [mul_sum,mul_sum]
  apply sum_le_sum
  intro i hi
  have h := (o.bound hq hr hv).coef i hi b hb
  have hx' := bound i hi _ hm
  have hh' : ‖(moebius k:ℂ)‖ ≤ 1 := by
    rw [Complex.norm_intCast]
    exact_mod_cast (abs_moebius_le_one (n:=k))
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  apply le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (mul_le_mul h (mul_le_mul_of_nonneg_right (mul_le_mul hh' hx' (abs_nonneg _) zero_le_one)
      (norm_nonneg _)) (by positivity) ((norm_nonneg _).trans h)) 2) (sq_nonneg _))
  unfold oldFee
  simp only [mul_pow,Real.sq_sqrt (by positivity : (0:ℝ) ≤ (b:ℝ)/R)]
  exact le_of_eq (by ring)

theorem sum_columns {ι : Type*} (I : Finset ℕ) (J : Finset ι) (g : ℕ → ℂ)
    (v : ℕ → ι → ℂ) (r : ℝ)
    (h : ∀ j ∈ J, ∑ i ∈ I, ‖g i‖^2 * ‖v i j‖^2 ≤ r) :
    ∑ i ∈ I, ‖g i‖^2 * ‖∑ j ∈ J, v i j‖^2 ≤ (J.card:ℝ)^2*r := by
  apply (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (cs J (v i)) (sq_nonneg (‖g i‖))).trans
  simp only [mul_left_comm (‖g _‖^2) (J.card:ℝ),←mul_sum]
  simp only [mul_sum (s:=J)]
  rw [sum_comm (s:=I)]
  apply (mul_le_mul_of_nonneg_left (sum_le_sum h) (Nat.cast_nonneg (α:=ℝ) J.card)).trans
  rw [sum_const,nsmul_eq_mul,sq,mul_assoc]

theorem shifted_old (l : Level N B W P A) (a : Drappeau f T K η) (hd : Band D Z)
    (hq : 0 < q) (he : q*R=N) (o : OldVector f R M C) (hv : M ∣ R)
    (v : ℕ → ℂ) (bound : ∀ i ∈ f.I, ∀ e ∈ A.divisors, |f.eig i e| ≤ U) :
    ∑ i ∈ f.I, ‖∑ d ∈ D, v d *
      (f.a i * rho (f.eig i) M (oldCoeff q R M o.xi i) (A*d))‖^2 ≤
      (M.divisors.card:ℝ)^2 * ((A.divisors.card:ℝ)^2*cuspMass P T K η Z C U D v) := by
  let c := oldCoeff q R M o.xi
  have rot (i : ℕ) :
      (∑ d ∈ D, v d * (f.a i * rho (f.eig i) M (c i) (A*d))) =
        f.a i * f.family.oldCol M A D v c i := by
    rw [project_old,mul_sum];apply sum_congr rfl;intros;exact mul_left_comm ..
  change ∑ i ∈ f.I, ‖∑ d ∈ D, v d * (f.a i * rho (f.eig i) M (c i) (A*d))‖^2 ≤ _
  simp only [rot,norm_mul,mul_pow,oldCol]
  apply sum_columns
  intro b hb
  have h0 := Nat.pos_of_mem_divisors hb
  have h1 : (Div q (smallX b A)).card ≤ A.divisors.card :=
    (card_filter_le ..).trans (divisors_le (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right b A)) l.ha)
  have h2 : 0 ≤ cuspMass P T K η Z C U D v := by
    have := dr_nn a hd.1
    have := hd.1
    have := energy_nn D v
    unfold cuspMass;positivity
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) _) (Nat.cast_le.mpr h1) 2) h2)
  have step (i : ℕ) (hi : i ∈ f.I) : c i b * left D A b v (f.family.eig i) =
      ∑ k ∈ Div q (smallX b A), c i b * ((moebius k:ℂ) * (f.eig i (smallX b A/k):ℂ) *
        col (dst D b A k) (lifted v b A k) (f.eig i)) := by
    rw [left_up (f.family.hf i hi) l.ha h0 hd.pos,mul_sum]; rfl
  apply le_trans _ (sum_columns _ _ f.a _ _ (fun k hk => shift_term l a hd hq he o hv hb hk v bound))
  apply sum_le_sum
  intro i hi
  rw [step i hi]

end MX58
