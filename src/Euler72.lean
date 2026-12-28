import Switch72
open Finset Filter
noncomputable section
namespace MX72
open MX MX19 MX19.Estimate MX19.Estimate.Spec
open MX48 (moduli bands band oriented Perm undo preserve invert tile low cut rough)
open MX55 (active55 tileSum highTile activeTags size routeB routeT routeW sorted55 perm55)
open MX71 (fits hasSingle)
open scoped FourierTransform Classical
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
variable {H d X q n k j c t : ℕ} {e : MX48.Ax} {x : Four}

open MX63.Central (localDen)
variable {P V Q : Finset ℕ} {v : ℕ}

def euler (P : Finset ℕ) (v : ℕ) (z : ℝ) :=
  (Nat.totient v:ℝ)⁻¹ * ∏ p ∈ P, (1 + z / (localDen v p:ℝ))

theorem gen (P : Finset ℕ) (v : ℕ) (z : ℝ) :
    euler P v z = ∑ S ∈ P.powerset, z^S.card / den v S := by
  rw [euler,prod_one_add,mul_sum]
  apply sum_congr rfl
  intro S _
  rw [den,prod_div_distrib,prod_const,div_eq_mul_inv,div_eq_mul_inv,mul_inv]
  ring

theorem trunc (P : Finset ℕ) (k v : ℕ) :
    price P k v = ∑ S ∈ P.powerset,
      if S.card ≤ 2*k then (-1:ℝ)^S.card / den v S else 0 := by
  rw [←sum_filter]
  let A := P.powerset.filter (fun S => S.card ≤ 2*k)
  have h : ∀ S ∈ A, S.card ∈ range (2*k+1) :=
    fun S hs => mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hs).2)
  rw [←sum_fiberwise_of_maps_to h,price]
  apply sum_congr rfl
  intro j hj
  have he : A.filter (fun S => S.card=j) = P.powersetCard j := by
    ext S
    simp only [A,mem_filter,mem_powerset,mem_powersetCard]
    have := mem_range.mp hj
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,by omega⟩,h.2⟩⟩
  rw [he]
  apply sum_congr rfl
  intro S hs
  rw [(mem_powersetCard.mp hs).2]

theorem tail_price (P : Finset ℕ) (k v : ℕ) :
    |price P k v - euler P v (-1)| ≤ euler P v 2 / 2^(2*k+1) := by
  rw [trunc,gen,gen,←sum_sub_distrib,sum_div]
  apply (abs_sum_le_sum_abs ..).trans
  apply sum_le_sum
  intro S _
  have hd : 0 ≤ den v S := by unfold den;positivity
  split
  · rw [sub_self,abs_zero]; positivity
  next hh =>
    rw [zero_sub,abs_neg,abs_div,abs_pow,abs_neg,abs_one,one_pow,abs_of_nonneg hd,
      div_right_comm]
    apply div_le_div_of_nonneg_right _ hd
    rw [one_le_div (by positivity : (0:ℝ)<2^(2*k+1))]
    exact pow_le_pow_right₀ (by norm_num) (by omega)

theorem positive (hp : ∀ p ∈ P, Nat.Prime p) (v : ℕ) :
    0 ≤ euler P v (-1) ∧ 0 ≤ euler P v 2 := by
  unfold euler
  constructor
  · apply mul_nonneg (by positivity)
    apply prod_nonneg
    intro p h
    have hb := (hp p h).two_le
    have hh : (1:ℝ) ≤ localDen v p := by
      exact_mod_cast (show 1 ≤ localDen v p by unfold localDen;split <;> omega)
    rw [neg_div,←sub_eq_add_neg]
    exact sub_nonneg.mpr ((div_le_iff₀ (by linarith)).mpr (by linarith))
  exact mul_nonneg (by positivity) (prod_nonneg fun _ _ => by positivity)

theorem cost_price (hp : ∀ p ∈ P, Nat.Prime p) (k v : ℕ) :
    max (price P k v) 0 ≤ euler P v (-1) + euler P v 2 / 2^(2*k+1) := by
  obtain ⟨hn,ht⟩ := positive hp v
  exact max_le (by linarith [(abs_le.mp (tail_price P k v)).2]) (by positivity)

theorem middle (a : MX53.Room H) (ht : t ≤ H/2) (hx : H ≤ X)
    (hp : okP H X P) (hv : ∀ v ∈ V, 0 < v) (Q : Finset ℕ) (k : ℕ) (B : ℝ) :
    (∑ e ∈ centralTags H B, count H X t e P Q V) ≤
      C0 H B * (∑ v ∈ V, (euler P v (-1) + euler P v 2 / 2^(2*k+1))) +
      ∑ e ∈ centralTags H B, ∑ v ∈ V, err H X t e P k v := by
  apply (real_table a ht hx hp hv Q k B).trans
  apply add_le_add_left
  apply mul_le_mul_of_nonneg_left (sum_le_sum fun v _ => cost_price (fun p h => (hp p h).1) k v)
  have := MX53.bp
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold C0 MX65.bill
  positivity
end MX72
