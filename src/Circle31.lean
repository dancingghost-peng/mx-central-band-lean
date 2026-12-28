import Whole31
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
open Finset
open MeasureTheory Real FourierTransform
open scoped FourierTransform ContDiff
noncomputable section
namespace MX19
set_option autoImplicit false
set_option maxHeartbeats 2200000
open MX18
open Filter
open MX
open scoped Classical
namespace Estimate


namespace Spec
open Set

open scoped Topology

def tone31 (n : ℕ) (x : ℝ) := Complex.exp (-((n:ℂ)*x)*(2*π*Complex.I))
def four31 (f : ℝ → ℂ) (n : ℕ) := ∫ x in (0:ℝ)..1, tone31 n x*f x

theorem tone_add31 (n : ℕ) (x y : ℝ) :
    tone31 n (x+y) = tone31 n x*tone31 n y := by
  unfold tone31;rw [← Complex.exp_add];push_cast;congr 1;ring

theorem period31 {f : ℝ → ℂ} (hp : Function.Periodic f 1) (n : ℕ) :
    Function.Periodic (fun t => tone31 n t*f t) 1 := by
  intro t
  have h : tone31 n 1 = 1 := by
    simpa [tone31] using Complex.exp_int_mul_two_pi_mul_I (-(n:ℤ))
  dsimp only
  rw [tone_add31,h,mul_one,hp t]

theorem tone_ne31 {d n : ℕ} (hd : 0 < d) (h : ¬d ∣ n) : tone31 n (1/d) ≠ 1 := by
  intro e
  obtain ⟨k,hk⟩ := Complex.exp_eq_one_iff.mp e
  have hπ := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  have p := mul_right_cancel₀
    (show (2:ℂ)*π*Complex.I ≠ 0 by exact mul_ne_zero (mul_ne_zero two_ne_zero hπ) Complex.I_ne_zero) hk
  push_cast at p
  have hd' : (d:ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  field_simp at p
  apply h
  rw [← Int.natCast_dvd_natCast]
  refine ⟨-k,?_⟩
  have e' : (n:ℂ) = (d:ℂ)*(-(k:ℂ)) := by linear_combination -p
  exact_mod_cast e'

theorem four_zero31 {f : ℝ → ℂ} (hp : Function.Periodic f 1) {d n : ℕ}
    (hd : 0 < d) (h : ¬d ∣ n) : four31 (fun x => f (d*x)) n = 0 := by
  let G := fun x : ℝ => tone31 n x * f (d*x)
  have p : Function.Periodic (fun x : ℝ => f (d*x)) 1 := by
    intro x;dsimp only;rw [mul_add];exact hp.nat_mul d _
  have he : ∀ x, G (1/d+x) = tone31 n (1/d)*G x := by
    intro x
    have hu : (d:ℝ) ≠ 0 := by positivity
    unfold G
    rw [tone_add31,mul_add,mul_one_div_cancel hu,add_comm 1,hp _,mul_assoc]
  have hm := (period31 p n).intervalIntegral_add_eq (1/d) 0
  change (∫ x in (1/(d:ℝ))..1/d+1, G x) = (∫ x in (0:ℝ)..0+1, G x) at hm
  simp only [zero_add] at hm
  have hi := intervalIntegral.integral_comp_add_left (a:=0) (b:=1) G (1/d)
  simp_rw [he,intervalIntegral.integral_const_mul,add_zero,hm] at hi
  exact (mul_eq_zero.mp (show (tone31 n (1/d)-1)*(∫ x in (0:ℝ)..1, G x) = 0 by
    rw [sub_mul,hi,one_mul,sub_self])).resolve_left (sub_ne_zero.mpr (tone_ne31 hd h))

theorem four_mul31 {f : ℝ → ℂ} (hp : Function.Periodic f 1) (hc : Continuous f)
    {d : ℕ} (hd : 0 < d) (k : ℕ) :
    four31 (fun x => f (d*x)) (d*k) = four31 f k := by
  let G := fun x : ℝ => tone31 k x*f x
  have hG : Continuous G := by unfold G tone31;fun_prop
  have e (x : ℝ) : tone31 (d*k) x * f (d*x) = G (d*x) := by
    unfold G tone31;push_cast;congr 3;ring
  have he := (period31 hp k).intervalIntegral_add_zsmul_eq (d:ℤ) 0
    (fun x y => hG.intervalIntegrable x y)
  simp only [zsmul_eq_mul,Int.cast_natCast,mul_one,zero_add] at he
  have hn : (d:ℝ) ≠ 0 := by positivity
  rw [four31]
  simp_rw [e]
  rw [intervalIntegral.integral_comp_mul_left G hn,mul_zero,mul_one]
  unfold G
  rw [he,Complex.real_smul,Complex.ofReal_inv,← mul_assoc,
    ← Complex.ofReal_natCast d,inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hn),one_mul]
  rfl

abbrev Field31 := ℝ → ℝ → ℂ
def scaled31 (F : Field31) (n : ℕ) (t : ℝ) :=
  (Real.sqrt n:ℂ)*four31 (fun x => F x (t/n)) n
def dilate31 (d : ℕ) (F : Field31) : Field31 := fun x y => F (d*x) (d*y)

theorem project31 {F : Field31} (hp : ∀ y : ℝ, 0 < y → Function.Periodic (fun x => F x y) 1)
    (hc : ∀ y : ℝ, 0 < y → Continuous (fun x => F x y)) {d n : ℕ} (hd : 0 < d)
    (hn : 0 < n) {t : ℝ} (ht : 0 < t) :
    scaled31 (dilate31 d F) n t =
      if d ∣ n then (Real.sqrt d:ℂ) * scaled31 F (n/d) t else 0 := by
  rw [scaled31]
  unfold dilate31
  have h : 0 < (d:ℝ)*(t/n) := by positivity
  split
  next hv =>
    let k := n/d
    have hk : 0 < k := Nat.div_pos (Nat.le_of_dvd hn hv) hd
    have hd' : d*k = n := Nat.mul_div_cancel' hv
    have e : (d:ℝ)*(t/n) = t/k := by
      have ee : (n:ℝ) = d*(k:ℝ) := by exact_mod_cast hd'.symm
      rw [ee];field_simp
    have b := four_mul31 (hp _ h) (hc _ h) hd k
    rw [hd',e] at b
    rw [e,b]
    have ee : (n:ℝ) = d*(k:ℝ) := by exact_mod_cast hd'.symm
    change _ = _ * ((Real.sqrt k:ℂ) * _)
    rw [ee,Real.sqrt_mul (by positivity),Complex.ofReal_mul,mul_assoc]
  next hv => rw [four_zero31 (hp _ h) hd hv,mul_zero]

def shape31 (hol : Bool) (k : ℕ) (ν : ℝ) (t : ℝ) : ℂ :=
  if hol then (↑((4*π)^(((k:ℝ)-1)/2) * t^((k:ℝ)/2) * Real.exp (-(2*π*t)) : ℝ):ℂ)
  else (Real.sqrt t:ℂ)* KK (Complex.I*order ν) (t/2)

theorem shape31_some {hol : Bool} {k : ℕ} {ν : ℝ}
    (ha : if hol then 2 ≤ k ∧ Even k else -(7/64)^2 ≤ ν) :
    ∃ t : ℝ, 0 < t ∧ shape31 hol k ν t ≠ 0 := by
  cases hol
  case true =>
    refine ⟨1,one_pos,?_⟩
    rw [shape31,if_pos rfl]
    exact Complex.ofReal_ne_zero.mpr (by positivity)
  case false =>
    have hb := abs_le.mp (imaginary (ν:=ν) ha)
    let v := Complex.I*order ν
    have h1 : 0 < (((1:ℂ)+v)/2).re := by simp [v];linarith [hb.2]
    have h2 : 0 < (((1:ℂ)-v)/2).re := by simp [v];linarith [hb.1]
    have hh : momentM (KK v) 1 ≠ 0 := by
      rw [(k_mell h1 h2).2,powerPi,← pl_pow (by positivity : 0 < 2*π)]
      exact div_ne_zero (mul_ne_zero (mul_ne_zero (pl_ne _ _)
        (Complex.Gamma_ne_zero_of_re_pos h1)) (Complex.Gamma_ne_zero_of_re_pos h2)) (by norm_num)
    by_contra! e
    apply hh
    rw [momentM]
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have h : 0 < y := hy
    have h₀ := e (2*y) (by positivity)
    rw [shape31,if_neg (by decide),mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)] at h₀
    have hg : KK v y = 0 := (mul_eq_zero.mp h₀).resolve_left
      (Complex.ofReal_ne_zero.mpr (by positivity))
    simp [densityM,hg]

end Spec

end Estimate
end MX19
