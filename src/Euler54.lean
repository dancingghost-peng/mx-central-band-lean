import Zero54
open Finset Filter
noncomputable section
namespace MX54
open MX MX18 MX19 MX19.Estimate MX48 MX49 MX50 MX53
open scoped FourierTransform ContDiff Classical
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 12000
open Real

def rad (d : ℕ) := ∏ p ∈ d.primeFactors, p
def radicals (Y : ℕ) := (Icc 1 Y).filter fun n => rad n = n
theorem euler {q Y : ℕ} (hq : 0 < q) (hy : q ≤ Y) :
    (q:ℝ)/q.totient = ∑ d ∈ radicals Y, if d ∣ q then 1/(d.totient:ℝ) else 0 := by
  have hp := Nat.totient_pos.mpr hq
  have ha (s : Finset ℕ) (hs : s ∈ q.primeFactors.powerset) :=
    Nat.primeFactors_prod (s:=s) (fun _ h => Nat.prime_of_mem_primeFactors (mem_powerset.mp hs h))
  have hq' := Nat.totient_mul_prod_primeFactors q
  have he : 0 < ∏ p ∈ q.primeFactors, (p-1) :=
    prod_pos (fun _ h => Nat.sub_pos_of_lt (Nat.prime_of_mem_primeFactors h).one_lt)
  calc
    _ = (∏ p ∈ q.primeFactors, (p:ℝ))/(∏ p ∈ q.primeFactors, ((p-1:ℕ):ℝ)) := by
      rw [←Nat.cast_prod,←Nat.cast_prod,div_eq_div_iff (by positivity) (by positivity),mul_comm _ (q.totient:ℝ)]
      exact_mod_cast hq'.symm
    _ = ∏ p ∈ q.primeFactors, (1 + 1/((p-1:ℕ):ℝ)) := by
      rw [←prod_div_distrib]
      apply prod_congr rfl
      intro p hp'
      have h := (Nat.prime_of_mem_primeFactors hp').one_lt
      have he : 0 < ((p-1:ℕ):ℝ) := by exact_mod_cast Nat.sub_pos_of_lt h
      field_simp
      rw [Nat.cast_sub (by omega : 1 ≤ p)]
      push_cast
      ring
    _ = _ := by
      rw [prod_one_add,←sum_filter]
      apply sum_bij (fun s _ => ∏ p ∈ s, p)
      · intro s hs
        have hd := dvd_trans (prod_dvd_prod_of_subset s _ (fun p => p) (mem_powerset.mp hs))
          (Nat.prod_primeFactors_dvd q)
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hd hq,
          (Nat.le_of_dvd hq hd).trans hy⟩,by unfold rad;rw [ha _ hs]⟩,hd⟩
      · intro s hs t ht hh
        exact (ha _ hs).symm.trans ((congrArg Nat.primeFactors hh).trans (ha _ ht))
      · intro n hn
        exact ⟨_,mem_powerset.mpr (Nat.primeFactors_mono (mem_filter.mp hn).2 hq.ne'),
          (mem_filter.mp (mem_filter.mp hn).1).2⟩
      intro s hs
      have hh : (∏ p ∈ s, p).totient = ∏ p ∈ s, (p-1) := by
        have hn : 0 < ∏ p ∈ s, p := prod_pos fun _ h =>
          Nat.pos_of_mem_primeFactors (mem_powerset.mp hs h)
        rw [Nat.totient_eq_div_primeFactors_mul,ha s hs,Nat.div_self hn,one_mul]
      rw [prod_div_distrib,prod_const_one,hh,Nat.cast_prod]

end MX54
