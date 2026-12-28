import Bins89
open Finset Filter Real
noncomputable section
namespace MX89
open MX MX19 MX48 MX53
open scoped Classical Topology
set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 16000
variable {H X q t l n d m p v i j r k N : ℕ} {Q S : Finset ℕ} {B Z : ℝ}

def neighbors (H p : ℕ) := (band H (key H p)).filter (p ≤ ·)
def clashes (H : ℕ) := (pool H).biUnion fun p => (neighbors H p).biUnion fun v =>
  MX55.multiples55 H (p*v)

theorem count_neighbors (a : Scale H) (hp : p ∈ pool H) :
    ((neighbors H p).card:ℝ) ≤ 3*p/T H := by
  have ht : 0 < T H := by linarith [a.th]
  have hb : p ∈ band H (key H p) := mem_filter.mpr ⟨hp,rfl⟩
  have hs : neighbors H p ⊆ Icc p (p+⌊2*(p:ℝ)/T H⌋₊) := by
    intro v hv
    obtain ⟨hv,hu⟩ := mem_filter.mp hv
    obtain ⟨h₁,h₂⟩ := spacing a hb hv
    have h3 : v-p ≤ ⌊2*(p:ℝ)/T H⌋₊ := by
      apply Nat.le_floor
      rw [Nat.cast_sub hu,le_div_iff₀ ht] 
      exact h₁.trans (by exact_mod_cast h₂)
    exact mem_Icc.mpr ⟨hu,by omega⟩
  have hh := (Nat.cast_le (α:=ℝ)).mpr (card_le_card hs)
  rw [Nat.card_Icc,show p+⌊2*(p:ℝ)/T H⌋₊+1-p=⌊2*(p:ℝ)/T H⌋₊+1 by omega,
    Nat.cast_add,Nat.cast_one] at hh
  have h := Nat.floor_le (by positivity : 0 ≤ 2*(p:ℝ)/T H)
  have hp' := a.huge.trans (inBand hb).2.2.2.1.le
  rw [mul_div_assoc] at h hh ⊢
  linarith [show (1:ℝ) ≤ p/T H by rwa [le_div_iff₀ ht,one_mul]]

theorem clash_bound (a : Scale H) :
    ((clashes H).card:ℝ) ≤ 6 * H * logScale H / T H := by
  have ht : 0 < T H := by linarith [a.th]
  unfold clashes
  refine (Nat.cast_le.mpr card_biUnion_le).trans ?_
  rw [Nat.cast_sum]
  have h := harmonic_le_one_add_log H
  simp only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] at h
  have hs : pool H ⊆ Icc 1 H := filter_subset .. 
  have he := (sum_le_sum_of_subset_of_nonneg hs (fun n _ _ => by positivity :
    ∀ n ∈ Icc 1 H, n ∉ pool H → (0:ℝ) ≤ (n:ℝ)⁻¹)).trans h
  calc
    _ ≤ ∑ p ∈ pool H, (3*H/T H) * (p:ℝ)⁻¹ := by
      apply sum_le_sum
      intro p hp
      have pp : 0<p := (mem_Icc.mp (mem_filter.mp hp).1).1
      refine (Nat.cast_le.mpr card_biUnion_le).trans ?_
      rw [Nat.cast_sum]
      calc
        _ ≤ ∑ _v ∈ neighbors H p, (H:ℝ)/(p*p:ℕ) := by
          apply sum_le_sum
          intro v hv
          exact (MX55.number H _).trans (div_le_div_of_nonneg_left (by positivity)
            (by positivity) (Nat.cast_le.mpr (Nat.mul_le_mul_left p (mem_filter.mp hv).2)))
        _ ≤ _ := by
          rw [sum_const,nsmul_eq_mul,Nat.cast_mul]
          refine (mul_le_mul_of_nonneg_right (count_neighbors a hp) (by positivity)).trans ?_
          exact le_of_eq (by field_simp)
    _ ≤ _ := by
      rw [←mul_sum]
      have hf : (1:ℝ)+log H ≤ 2*logScale H := by linarith [a.room.lo,a.room.one]
      refine (mul_le_mul_of_nonneg_left (he.trans hf) (by positivity : (0:ℝ)≤3*H/T H)).trans ?_
      exact le_of_eq (by ring)

def rim (H : ℕ) := ⌊(H:ℝ)/T H⌋₊
def edges (H t : ℕ) :=
  Icc (Labels.lower H) (Labels.lower H + rim H) ∪ Icc (t-rim H) t

theorem edge_bound (a : Scale H) : ((edges H t).card:ℝ) ≤ 4*H/T H := by
  have ht : 0 < T H := by linarith [a.th]
  have he : (edges H t).card ≤ 2*rim H+2 := by
    refine card_union_le _ _ |>.trans ?_
    rw [Nat.card_Icc,Nat.card_Icc];omega
  have h := (Nat.cast_le (α:=ℝ)).mpr he
  push_cast at h
  have hr : (rim H:ℝ) ≤ H/T H := Nat.floor_le (by positivity)
  have hu : 1 ≤ (H:ℝ)/T H := by rw [le_div_iff₀ ht,one_mul];exact a.thH
  rw [mul_div_assoc]
  linarith

def damage (H X t : ℕ) := (Icc 1 (H/2)) ∩
  ((edges H t ∪ clashes H) ∪ MX78.spoiled (MX77.y0 H) X)

theorem damaged (a : Scale H) (_hx : H ≤ X) (hu : X < 2*H)
    (sp : ((MX78.spoiled (MX77.y0 H) X).card:ℝ) ≤ X * logScale H^(-(80:ℝ))) :
    ((damage H X t).card:ℝ)*logScale H^72 ≤ 12 * H := by
  have ht : 0 < T H := by linarith [a.th]
  have hL := a.room.oneL
  have hcard : (damage H X t).card ≤ (edges H t).card + (clashes H).card +
      (MX78.spoiled (MX77.y0 H) X).card :=
    (card_le_card (inter_subset_right ..)).trans
     ((card_union_le ..).trans (Nat.add_le_add (card_union_le ..) le_rfl))
  have h := (Nat.cast_le (α:=ℝ)).mpr hcard
  push_cast at h
  rw [rpow_neg a.room.pos.le,show (80:ℝ) = ↑(80:ℕ) by norm_num,rpow_natCast,←div_eq_mul_inv] at sp
  change _ ≤ (X:ℝ)/T H at sp
  have hX : (X:ℝ) ≤ 2*H := by exact_mod_cast hu.le
  have hb : ((damage H X t).card:ℝ) ≤ 12*H*logScale H/T H := by
    refine h.trans ((add_le_add (add_le_add (edge_bound a) (clash_bound a)) sp).trans ?_)
    rw [←add_div,←add_div]
    exact div_le_div_of_nonneg_right (by nlinarith) ht.le
  refine (mul_le_mul_of_nonneg_right hb (pow_nonneg a.room.pos.le 72)).trans ?_
  rw [div_mul_eq_mul_div,div_le_iff₀ ht,mul_assoc,←pow_succ']
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL (by decide : 73 ≤ 80)) (by positivity)
end MX89
