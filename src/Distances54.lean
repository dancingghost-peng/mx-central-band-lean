import Chord54
open Finset Filter
noncomputable section
namespace MX54
open MX MX18 MX19 MX19.Estimate MX48 MX49 MX50 MX53
open scoped FourierTransform ContDiff Classical
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 12000
open Real

variable {n l : ℕ}
def chargeD (D : ℝ) (j : ℕ) := if j=0 then D else 14*D*(j:ℝ)⁻¹
theorem charge_nn {D : ℝ} (hd : 0 ≤ D) (j : ℕ) : 0 ≤ chargeD D j := by
  unfold chargeD;split <;> positivity

theorem spacing (hn : 0 < n) (hc : l.Coprime n) {D : ℝ} (hd : 0 ≤ D) :
    (∑ j ∈ range n, chargeD D (nearInt n (l*j%n))) ≤ 2*(D+14*D*(1+log n)) := by
  let F (j : ℕ) := l*j%n
  have hi : Set.InjOn F ↑(range n) := by
    intro a ha b hb he
    have e := Nat.ModEq.cancel_left_of_coprime hc.symm (show l*a ≡ l*b [MOD n] from he)
    rwa [Nat.ModEq,Nat.mod_eq_of_lt (mem_range.mp ha),Nat.mod_eq_of_lt (mem_range.mp hb)] at e
  change (∑ j ∈ range n, chargeD D (nearInt n (F j))) ≤ _
  rw [←sum_image (f:=fun j => chargeD D (nearInt n j)) hi]
  apply le_trans (b:=∑ j ∈ range n, chargeD D (nearInt n j))
  · exact sum_le_sum_of_subset_of_nonneg (by
      intro j hj
      obtain ⟨t,ht,rfl⟩ := mem_image.mp hj
      exact mem_range.mpr (Nat.mod_lt _ hn)) (fun _ _ _ => charge_nn hd _)
  rw [←sum_fiberwise_of_maps_to (t:=insert 0 (Icc 1 n)) (g:=nearInt n)
    (fun j hj => by simp [nearInt];omega)]
  apply le_trans (b:=2*∑ t ∈ insert 0 (Icc 1 n), chargeD D t)
  · rw [mul_sum]
    apply sum_le_sum
    intro t _
    have he : ((range n).filter fun j => nearInt n j = t) ⊆ ({t,n-t} : Finset ℕ) := by
      intro j hj
      obtain ⟨h₁,h₂⟩ := mem_filter.mp hj
      have hh := mem_range.mp h₁
      unfold nearInt at h₂
      rw [mem_insert,mem_singleton]
      omega
    have hh : (((range n).filter fun j => nearInt n j = t).card:ℝ) ≤ 2 := by
      exact_mod_cast ((card_le_card he).trans (card_le_two : (#{t,n-t} : ℕ) ≤ 2))
    apply le_trans _ (mul_le_mul_of_nonneg_right hh (charge_nn hd t))
    rw [←nsmul_eq_mul,←sum_const]
    exact le_of_eq (sum_congr rfl (fun j hj => congrArg _ (mem_filter.mp hj).2))
  rw [sum_insert (by simp),show chargeD D 0 = D by simp [chargeD]]
  have h := harmonic_le_one_add_log n
  simp only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] at h
  apply mul_le_mul_of_nonneg_left (add_le_add le_rfl _) (by norm_num)
  apply le_trans _ (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 14*D))
  rw [mul_sum]
  exact le_of_eq (sum_congr rfl fun j hj => if_neg (by have := mem_Icc.mp hj;omega))

end MX54
