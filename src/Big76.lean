import Break76
open Finset Filter
noncomputable section
namespace MX76
open MX MX19 MX19.Estimate MX19.Estimate.Spec
open MX72 (centralTags keep)
open MX75 (mass)
open Real
open scoped FourierTransform Classical ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 20000
variable {H d X M N l u R Z r W k t Y v n m p q : ℕ} {P Q : Finset ℕ} {B : ℝ}

theorem many (hz : 0 < Z) (hn : 0 < n) (hu : n ≤ (Z+1)^r)
    (hr : coarse Z n) : n.divisors.card ≤ 2^r := by
  let Ω := ∑ p ∈ n.primeFactors, n.factorization p
  have h₁ : (Z+1)^Ω ≤ n := by
    apply le_trans _ (Nat.prod_primeFactors_pow_factorization hn.ne').ge
    unfold Ω
    rw [←prod_pow_eq_pow_sum]
    exact prod_le_prod' (fun p h => Nat.pow_le_pow_left (hr p h) _)
  have hh : Ω ≤ r := by
    by_contra! he
    exact (h₁.trans hu).not_gt (Nat.pow_lt_pow_right (by omega : 1 < Z+1) he)
  apply le_trans _ (Nat.pow_le_pow_right (by decide : 0 < 2) hh)
  unfold Ω
  rw [Nat.card_divisors hn.ne',←prod_pow_eq_pow_sum]
  exact prod_le_prod' (fun p _ => Nat.lt_two_pow_self)

theorem bound_big (hz : 0 < Z) (hm : 0 < m) (hu : m ≤ (Z+1)^r) :
    (big Z m).card ≤ 2^r := by
  let S := big Z m
  have hl : S.lcm id ∣ m := Finset.lcm_dvd (fun d hd => Nat.dvd_of_mem_divisors (mem_filter.mp hd).1)
  have hp := Nat.pos_of_dvd_of_pos hl hm
  have hr : coarse Z (S.lcm id) := by
    intro p h
    obtain ⟨hpp,hd,_⟩ := Nat.mem_primeFactors.mp h
    obtain ⟨d,ha,hv⟩ := (hpp.prime.dvd_finsetProd_iff id).mp (hd.trans (Finset.lcm_dvd_prod S id))
    obtain ⟨ht,hf⟩ := mem_filter.mp ha
    exact hf p (Nat.mem_primeFactors.mpr ⟨hpp,hv,(Nat.pos_of_mem_divisors ht).ne'⟩)
  have hsub : S ⊆ (S.lcm id).divisors :=
    fun _ h => Nat.mem_divisors.mpr ⟨Finset.dvd_lcm h,hp.ne'⟩
  exact (card_le_card hsub).trans (many hz hp ((Nat.le_of_dvd hm hl).trans hu) hr)

def reads (Q : Finset ℕ) (m : ℕ) := Q.filter fun q => q ∣ m

theorem nreads (hz : 0 < Z) (hm : 0 < m) (hu : m ≤ (Z+1)^r)
    (ha : ∀ q ∈ Q, clean Y Z q) :
    ((reads Q m).card:ℝ) ≤ cnt Y m * 2^r := by
  have hs : reads Q m ⊆ ((pieces Y m) ×ˢ (big Z m)).image (fun x => x.1*x.2) := by
    intro q h
    exact restrict_split hm (mem_filter.mp h).2 (ha q (mem_filter.mp h).1)
  have h := (card_le_card hs).trans card_image_le
  rw [card_product] at h
  unfold cnt
  exact_mod_cast h.trans (Nat.mul_le_mul_left _ (bound_big hz hm hu))

end MX76
