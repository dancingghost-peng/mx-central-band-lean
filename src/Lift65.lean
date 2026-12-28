import Rule55
import Mathlib.Data.ZMod.Units
open Finset
noncomputable section
namespace MX65
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 3200000
section
variable {G T : Type} [Group G] [Group T] [Fintype G] [Fintype T]
def fiber (π : G →* T) (y : T) := univ.filter fun g => π g = y
theorem fiber_size (π : G →* T) (hp : Function.Surjective π) (y : T) :
    Fintype.card T * (fiber π y).card = Fintype.card G := by
  have same (z : T) : (fiber π z).card = (fiber π y).card := by
    obtain ⟨x,hx⟩ := hp (y*z⁻¹)
    refine card_bij' (fun a _ => x*a) (fun a _ => x⁻¹*a) ?_ ?_ ?_ ?_
    · intro a ha
      simp [fiber,map_mul,hx,(mem_filter.mp ha).2]
    · intro a ha
      simp [fiber,map_mul,map_inv,hx,(mem_filter.mp ha).2,mul_assoc]
    · intros; simp
    · intros; simp
  have h := sum_fiberwise_of_maps_to (s:=univ) (t:=univ) (g:=π)
    (fun i _ => mem_univ _) (fun _ => (1:ℕ))
  simp only [sum_const,smul_eq_mul,mul_one,card_univ] at h
  change ∑ z : T, (fiber π z).card = Fintype.card G at h
  simpa only [same,sum_const,smul_eq_mul,card_univ] using h

theorem centered (π : G →* T) (hp : Function.Surjective π) (y : T) (a : G → ℝ) :
    (∑ x ∈ fiber π y, (a x - (∑ g, a g)/(Fintype.card G:ℝ))) =
      (∑ x ∈ fiber π y, a x) - (∑ g, a g)/(Fintype.card T:ℝ) := by
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul]
  have hg : (0:ℝ) < Fintype.card G := by positivity
  have ht : (0:ℝ) < Fintype.card T := by positivity
  have hh : (Fintype.card T : ℝ)*(fiber π y).card = Fintype.card G := by
    exact_mod_cast fiber_size π hp y
  congr 1
  field_simp
  nlinarith [congrArg (fun t : ℝ => t * ∑ g, a g) hh]
end

variable {c q : ℕ} [NeZero c] [NeZero q]
def down (c q : ℕ) := ZMod.unitsMap (dvd_mul_left q c)
theorem count_lifts (hc : c.Prime) (y : (ZMod q)ˣ) :
    (fiber (down c q) y).card = if c ∣ q then c else c-1 := by
  have h := fiber_size (down c q) (ZMod.unitsMap_surjective _) y
  rw [ZMod.card_units_eq_totient,ZMod.card_units_eq_totient] at h
  apply Nat.eq_of_mul_eq_mul_left (Nat.totient_pos.mpr (NeZero.pos q))
  rw [h]
  split
  · rw [Nat.totient_mul_of_prime_of_dvd hc (by assumption),mul_comm]
  · rw [Nat.totient_mul_of_prime_of_not_dvd hc (by assumption),mul_comm]

def lifted (c q : ℕ) [NeZero c] [NeZero q] (y : (ZMod q)ˣ)
    (a : (ZMod (c*q))ˣ → ℝ) :=
    ∑ x ∈ fiber (down c q) y, (a x - (∑ g, a g)/((c*q).totient:ℝ))^2

theorem lift_square (hc : c.Prime) (y : (ZMod q)ˣ) (a : (ZMod (c*q))ˣ → ℝ) :
    ((∑ x ∈ fiber (down c q) y, a x) - (∑ g, a g)/(q.totient:ℝ))^2 ≤
      c * lifted c q y a := by
  have h := centered (down c q) (ZMod.unitsMap_surjective _) y a
  rw [ZMod.card_units_eq_totient,ZMod.card_units_eq_totient] at h
  rw [←h]
  have hh := sum_mul_sq_le_sq_mul_sq (fiber (down c q) y) (fun _ => (1:ℝ))
    (fun x => a x - (∑ g, a g)/((c*q).totient:ℝ))
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at hh
  apply hh.trans
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  rw [count_lifts hc]
  split <;> omega

theorem expand_lift (y : (ZMod q)ˣ) (a : (ZMod (c*q))ˣ → ℝ) :
    lifted c q y a = (∑ x ∈ fiber (down c q) y, a x ^ 2)
     - 2*((∑ g, a g)/((c*q).totient:ℝ))*(∑ x ∈ fiber (down c q) y, a x)
     + ((∑ g, a g)/((c*q).totient:ℝ))*((∑ g, a g)/(q.totient:ℝ)) := by
  have h := centered (down c q) (ZMod.unitsMap_surjective _) y a
  rw [ZMod.card_units_eq_totient,ZMod.card_units_eq_totient,sum_sub_distrib,sum_const,nsmul_eq_mul] at h
  have ht := sub_right_inj.mp h
  unfold lifted
  simp only [sub_sq,sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul]
  simp only [←mul_sum,←sum_mul]
  rw [←ht]
  ring

theorem level65 {a b W : ℕ} (ha : a.Prime) (hb : b.Prime) (hw : Squarefree W)
    (h : (a*b).Coprime W) : Squarefree (Nat.lcm a b * W) := by
  rw [Nat.squarefree_mul (h.of_dvd_left (Nat.lcm_dvd (dvd_mul_right ..) (dvd_mul_left ..)))]
  refine ⟨?_,hw⟩
  by_cases he : a=b
  · subst b;simpa using ha.squarefree
  have hc := (Nat.coprime_primes ha hb).mpr he
  rw [hc.lcm_eq_mul]
  exact (Nat.squarefree_mul hc).mpr ⟨ha.squarefree,hb.squarefree⟩
end MX65
