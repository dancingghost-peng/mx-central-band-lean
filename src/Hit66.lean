import Lift65
open Finset
noncomputable section
namespace MX65
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

variable {c q : ℕ} [NeZero c] [NeZero q]
variable {ι : Type} (I : Finset ι) (u : ι → (ZMod (c*q))ˣ) (a : ι → ℝ)

def piles (x : (ZMod (c*q))ˣ) := ∑ i ∈ I, if u i = x then a i else 0

theorem piles_sum : ∑ x, piles I u a x = ∑ i ∈ I, a i := by
  unfold piles
  rw [sum_comm]
  simp

theorem piles_on (y : (ZMod q)ˣ) :
    (∑ x ∈ fiber (down c q) y, piles I u a x) =
    ∑ i ∈ I, if down c q (u i) = y then a i else 0 := by
  unfold piles
  rw [sum_comm]
  simp [fiber]

theorem per_record (hc : c.Prime) (y : (ZMod q)ˣ) :
    ((∑ i ∈ I, if down c q (u i) = y then a i else 0) - (∑ i ∈ I, a i)/(q.totient:ℝ))^2
      ≤ c * lifted c q y (piles I u a) := by
  rw [←piles_on,←piles_sum I u]
  exact lift_square hc y _

theorem pairs_on (y : (ZMod q)ˣ) :
    (∑ x ∈ fiber (down c q) y, piles I u a x ^ 2) =
      ∑ i ∈ I, ∑ j ∈ I, if down c q (u i)=y ∧ u i=u j then a i*a j else 0 := by
  have h (x : (ZMod (c*q))ˣ) : piles I u a x ^ 2 =
      ∑ i ∈ I, if u i=x then a i * piles I u a (u i) else 0 := by
    rw [sq]
    conv => lhs; lhs; unfold piles
    rw [sum_mul]
    apply sum_congr rfl
    intro i _
    split
    · rename_i he;rw [he]
    · rw [zero_mul]
  simp_rw [h]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_ite_eq]
  simp only [fiber,mem_filter,mem_univ,true_and]
  split
  · rename_i he
    rw [piles,mul_sum]
    apply sum_congr rfl
    intro j _
    simp [he,eq_comm]
  · rename_i he
    simp [he]

omit [NeZero c] [NeZero q] in
theorem same_lift {n m : ℕ} (hn : n.Coprime (c*q)) (hm : m.Coprime (c*q)) :
    ZMod.unitOfCoprime n hn = ZMod.unitOfCoprime m hm ↔ n ≡ m [MOD c*q] := by
  rw [←Units.val_inj,ZMod.coe_unitOfCoprime,ZMod.coe_unitOfCoprime,ZMod.natCast_eq_natCast_iff]

omit [NeZero c] [NeZero q] in
theorem lower_class {n : ℕ} (hn : n.Coprime (c*q)) :
    down c q (ZMod.unitOfCoprime n hn) =
      ZMod.unitOfCoprime n (hn.of_dvd_right (dvd_mul_left q c)) := by
  apply Units.ext
  change ZMod.castHom (dvd_mul_left q c) (ZMod q)
    ((ZMod.unitOfCoprime n hn : (ZMod (c*q))ˣ) : ZMod (c*q)) = _
  rw [ZMod.coe_unitOfCoprime,map_natCast,ZMod.coe_unitOfCoprime]

theorem first_frequency (c q : ℕ) [NeZero c] [NeZero q] (w : (ZMod (c*q))ˣ → ℝ) :
    (∑ y : (ZMod q)ˣ, lifted c q y w) =
      ∑ x, (w x - (∑ g, w g)/((c*q).totient:ℝ))^2 := by
  unfold lifted fiber
  rw [←sum_fiberwise_of_maps_to (s:=univ) (t:=univ) (g:=down c q)
    (fun i _ => mem_univ _) (fun x => (w x - (∑ g, w g)/((c*q).totient:ℝ))^2)]
  apply sum_congr rfl
  intro y _
  apply sum_congr _ (fun _ _ => rfl)
  ext x
  simp
end MX65
