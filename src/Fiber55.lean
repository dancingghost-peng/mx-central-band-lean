import End54
import Select48
import Tiny48
open Finset Filter
noncomputable section
namespace MX55
open MX MX18 MX19 MX19.Estimate MX48 MX49 MX50 MX53 MX54
open scoped FourierTransform ContDiff Classical
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000
open Real
variable {H W X i d t n : ℕ} {hw : 0 < W} {Q : Finset ℕ} {b : ℝ}

abbrev rows55 (H i : ℕ) (hw : 0 < W) := ((lab H i).grid hw).all
theorem axes {x : Four} (hx : x ∈ rows55 H i hw) :
    0 < x.prod ∧ rough (cut H) x.prod := by
  obtain ⟨⟨hu,hv⟩,hk,hj⟩ := tile_mem.mp ((lab H i).tag_mem hx).2
  obtain ⟨a,ha⟩ := (mem_filter.mp hu).2
  obtain ⟨b,hb⟩ := (mem_filter.mp hv).2
  obtain ⟨c,hc⟩ := (mem_filter.mp hk).2
  obtain ⟨e,he⟩ := (mem_filter.mp hj).2
  exact ⟨by unfold Four.prod;positivity,rough_prod (rough_prod hc he) (rough_prod ha hb)⟩

theorem all_prod (a : Room H) (hi : i ∈ indices H) {x : Four} (hx : x ∈ rows55 H i hw) :
    x.prod ≤ H^3 := by
  obtain ⟨y,hy,_,ht,_⟩ := witness hi
  have hy' : y ∈ tile H (dims H i) := hy
  have hx' : x ∈ tile H (dims H i) := ((lab H i).tag_mem hx).2
  obtain ⟨⟨u,v⟩,k,j⟩ := tile_mem.mp hx'
  obtain ⟨⟨u',v'⟩,k',j'⟩ := tile_mem.mp hy'
  have step {l m r : ℕ} (h : m ∈ roughAxis H l (2*l)) (g : r ∈ roughAxis H l (2*l)) :
      m ≤ 2*r :=
    (mem_Ico.mp (mem_filter.mp h).1).2.le.trans (Nat.mul_le_mul_left _ (mem_Ico.mp (mem_filter.mp g).1).1)
  have hH : 10 ≤ H := by exact_mod_cast (high_room a).2.1
  calc
    x.prod ≤ (2*y.k*(2*y.j))*(2*y.u*(2*y.v)) :=
      Nat.mul_le_mul (Nat.mul_le_mul (step k k') (step j j')) (Nat.mul_le_mul (step u u') (step v v'))
    _ = 16*y.prod := by unfold Four.prod; ring
    _ ≤ 16*H := by omega
    _ ≤ H^3 := by rw [pow_succ]; exact Nat.mul_le_mul_right H (by nlinarith)

theorem fiber_three (s : Finset Four) (hn : 0 < n) :
    (s.filter (fun x => x.prod = n)).card ≤ n.divisors.card ^ 3 := by
  let R := n.divisors
  have h : (R ×ˢ R ×ˢ R).card = n.divisors.card ^ 3 := by
    rw [card_product,card_product]; unfold R; ring
  rw [←h]
  apply card_le_card_of_injOn (fun x => (x.k,x.j,x.u))
  · intro x hx
    have he := (mem_filter.mp hx).2
    change (x.k,x.j,x.u) ∈ R ×ˢ R ×ˢ R
    rw [mem_product,mem_product]
    have mem {z : ℕ} (h : z ∣ x.k*x.j*(x.u*x.v)) : z ∈ R :=
      Nat.mem_divisors.mpr ⟨he ▸ (show z ∣ x.prod from h),hn.ne'⟩
    exact ⟨mem (dvd_mul_of_dvd_left (dvd_mul_right ..) _),mem (dvd_mul_of_dvd_left (dvd_mul_left ..) _),
      mem (dvd_mul_of_dvd_right (dvd_mul_right ..) _)⟩
  intro x hx y hy he
  have h₁ := (mem_filter.mp hx).2
  have h₂ := (mem_filter.mp hy).2
  rcases x with ⟨u,j,k,v⟩
  rcases y with ⟨w,m,l,z⟩
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl,rfl,rfl⟩ := he
  change k*j*(u*v) = n at h₁
  change k*j*(u*z) = n at h₂
  rw [←mul_assoc] at h₁ h₂
  have hv : 0 < k*j*u := Nat.pos_of_dvd_of_pos (h₁ ▸ dvd_mul_right (k*j*u) v) hn
  rw [Nat.eq_of_mul_eq_mul_left hv (h₁.trans h₂.symm)]

theorem fiber55 (a : Room H) (hi : i ∈ indices H)
    {s : Finset Four} (hs : s ⊆ rows55 H i hw) (hn : n ∈ s.image Four.prod) :
    ((s.filter (fun x => x.prod = n)).card:ℝ) ≤ MX53.B^3 := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hn
  obtain ⟨hp,hr⟩ := axes (hs hx)
  have ht := few (by exact_mod_cast (show 1 < H from a.big)) hp (all_prod a hi (hs hx)) hr
  apply (Nat.cast_le.mpr (fiber_three s hp)).trans
  rw [Nat.cast_pow]
  exact pow_le_pow_left₀ (by positivity) ht 3

theorem grid_cap (a : Room H) (hi : i ∈ indices H) (X : ℕ) :
    ((((lab H i).grid hw).prune X).cap:ℝ) ≤ MX53.B^3 := by
  apply (Nat.le_floor_iff (by have := MX53.bp; positivity : 0 ≤ MX53.B^3)).mp
  apply Finset.sup_le
  intro n hn
  exact Nat.le_floor (fiber55 a hi (hw:=hw) (filter_subset (eligible X) (rows55 H i hw)) hn)

end MX55
