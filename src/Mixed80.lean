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

theorem initial (t : ℕ) (f : ℕ → ℝ) :
    pre t f + f 0 = (∑ m ∈ range t, f m) + f t := by
  rw [←Finset.sum_range_succ]
  have he : range (t+1) = insert 0 (Icc 1 t) := by
    ext m;simp only [mem_range,mem_insert,mem_Icc];omega
  rw [he,sum_insert (by simp),pre,add_comm]

theorem scaled (hd : 0<d) (X p q t : ℕ) :
    pre t (mixed X p q d) =
      ∑ a ∈ d.divisors, (moebius a:ℝ) * ∑ i ∈ Icc 1 (t/a), residue X q (p*a*i) := by
  unfold pre mixed
  rw [mob hd]
  apply sum_congr rfl
  intro a _
  congr 1
  exact sum_congr rfl (fun i _ => by rw [rho,mul_comm _ p,mul_assoc])

theorem mu_le (a : ℕ) : |(moebius a:ℝ)| ≤ 1 := by
  exact_mod_cast (abs_moebius_le_one (n:=a))

theorem pre_mixed (hq : 0<q) (hd : 0<d) (hx : X.Coprime q) (p t : ℕ) :
    |pre t (mixed X p q d)| ≤ 2*tau d := by
  rw [scaled hd]
  apply (abs_sum_le_sum_abs ..).trans
  apply le_trans (b:=∑ _a ∈ d.divisors, (2:ℝ))
  · apply sum_le_sum
    intro a _
    have hh : Icc 1 (t/a) = Ico 1 (t/a+1) := by
      ext i;simp
    rw [abs_mul,hh]
    exact (mul_le_of_le_one_left (abs_nonneg _) (mu_le a)).trans
      (MX77.stretch hq hx _ _ _)
  rw [sum_const,nsmul_eq_mul,tau,mul_comm]

theorem repeated (hq : 0<q) (hx : X.Coprime q) (a v : ℕ) :
    (∑ i ∈ range (q*v), residue X q (a*i)) = 0 := by
  by_cases ha : a.Coprime q
  · induction v with
    | zero => simp
    | succ v ih =>
      have he (i : ℕ) : residue X q (a*(q+i)) = residue X q (a*i) := by
        rw [←MX77.reduce_arg X q (a*(q+i)),Nat.mul_add,Nat.add_mod,Nat.mul_mod_left,
          zero_add,Nat.mod_mod,MX77.reduce_arg]
      rw [Nat.mul_succ,add_comm,sum_range_add]
      simp only [he,MX77.fullcycle hq ha,ih,add_zero]
  simp [MX77.nonunit hx ha]

theorem mixed_zero (hq : 0<q) (hd : 0<d) (hx : X.Coprime q) (p : ℕ) :
    pre (q*d) (mixed X p q d) = 0 := by
  rw [scaled hd]
  apply sum_eq_zero
  intro a ha
  have ht : q*d/a = q*(d/a) := Nat.mul_div_assoc q (Nat.dvd_of_mem_divisors ha)
  rw [ht]
  have hh := initial (q*(d/a)) (fun i => residue X q (p*a*i))
  have he : residue X q (p*a*(q*(d/a))) = residue X q 0 := by
    rw [←MX77.reduce_arg X q (p*a*(q*(d/a))),Nat.mod_eq_zero_of_dvd
      (dvd_mul_of_dvd_right (dvd_mul_right q _) _)]
  simp only [repeated hq hx,he,zero_add,mul_zero] at hh
  exact mul_eq_zero_of_right _ (add_right_cancel (hh.trans (zero_add _).symm))

end MX80

