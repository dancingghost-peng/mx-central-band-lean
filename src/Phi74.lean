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

def sfac (p : ℕ) : ℝ := (1-(p:ℝ)⁻¹)*(1+(p:ℝ)⁻¹)
theorem sfac_prod (hd : 0 < d) :
    (∏ p ∈ Icc 2 d, sfac p) = ((d:ℝ)+1)/(2*d) := by
  induction d,hd using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [prod_Icc_succ_top (by omega),ih,sfac]
    push_cast
    have hp : (n:ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    field_simp
    ring

theorem sfac_low (hd : 0 < d) : 1/2 ≤ ∏ p ∈ d.primeFactors, sfac p := by
  have hs : d.primeFactors ⊆ Icc 2 d := fun p hp => mem_Icc.mpr
    ⟨(Nat.prime_of_mem_primeFactors hp).two_le,Nat.le_of_dvd hd (Nat.dvd_of_mem_primeFactors hp)⟩
  apply le_trans (b:=∏ p ∈ Icc 2 d, sfac p)
  · rw [sfac_prod hd,div_le_div_iff₀ (by norm_num) (by positivity)];linarith
  apply prod_le_prod_of_subset_of_le_one hs
  · intro p hp
    have h : 1 ≤ (p:ℝ) := by exact_mod_cast (show 1 ≤ p by have := (mem_Icc.mp hp).1;omega)
    exact mul_nonneg (sub_nonneg.mpr (inv_le_one_of_one_le₀ h)) (by positivity)
  intro p _ _
  unfold sfac
  nlinarith [sq_nonneg (p:ℝ)⁻¹]

theorem recip (hd : 0 < d) :
    (∏ p ∈ d.primeFactors, (1+(p:ℝ)⁻¹)) ≤ 1+log d := by
  have ha := harmonic_le_one_add_log d
  simp only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] at ha
  have hs (s : Finset ℕ) (h : s ∈ d.primeFactors.powerset) :=
    Nat.primeFactors_prod (s:=s) (fun _ h' => Nat.prime_of_mem_primeFactors (mem_powerset.mp h h'))
  let f := fun s : Finset ℕ => ∏ p ∈ s, p
  have hi : Set.InjOn f ↑d.primeFactors.powerset := by
    intro s h t h' he
    exact (hs s h).symm.trans ((congrArg Nat.primeFactors he).trans (hs t h'))
  have sub : d.primeFactors.powerset.image f ⊆ Icc 1 d := by
    intro x hx
    obtain ⟨s,h,rfl⟩ := mem_image.mp hx
    have he : f s ∣ d := (prod_dvd_prod_of_subset s _ (fun p => p) (mem_powerset.mp h)).trans
      (Nat.prod_primeFactors_dvd d)
    exact mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos he hd,Nat.le_of_dvd hd he⟩
  rw [prod_one_add]
  apply le_trans _ ((sum_le_sum_of_subset_of_nonneg sub
    (fun p _ _ => by positivity : ∀ p ∈ Icc 1 d, p ∉ d.primeFactors.powerset.image f → 0 ≤ (p:ℝ)⁻¹)).trans ha)
  rw [sum_image hi]
  exact le_of_eq (sum_congr rfl fun s _ => by rw [prod_inv_distrib,←Nat.cast_prod])

theorem phi (hd : 0 < d) : (d:ℝ)/d.totient ≤ 2*(1+log d) := by
  have he := congrArg (fun x : ℚ => (x:ℝ)) (Nat.totient_eq_mul_prod_factors d)
  simp only [Rat.cast_mul,Rat.cast_prod,Rat.cast_natCast,Rat.cast_sub,Rat.cast_one,Rat.cast_inv] at he
  have hf := sfac_low hd
  unfold sfac at hf
  rw [prod_mul_distrib] at hf
  apply le_trans _ (mul_le_mul_of_nonneg_left (recip hd) (by norm_num : (0:ℝ) ≤ 2))
  have hp := Nat.totient_pos.mpr hd
  rw [div_le_iff₀ (by positivity),he]
  linarith [mul_le_mul_of_nonneg_left hf (by positivity : 0 ≤ (d:ℝ))]

end MX74
