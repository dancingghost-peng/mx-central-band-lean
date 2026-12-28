import Bins49
open Finset Filter
noncomputable section
namespace MX49
open MX MX19 MX18 MX48
open scoped Classical ContDiff
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
variable {H i X R U j v : ℕ} {r : ℤ} {e : ℤ × ℕ}

def J (H i : ℕ) := (sizes H i).j
theorem scale_table (hi : i ∈ indices H) :
    (H:ℝ)/(logScale H)^20 ≤ 16*((M H i).n*((K H i).n*J H i:ℝ)) := by
  obtain ⟨x,hx,hg,_⟩ := witness hi
  have ht : x ∈ tile H (dims H i) := hx
  obtain ⟨⟨hu,hv⟩,hk,hj⟩ := tile_mem.mp ht
  have ht' : x.prod ≤ 16*((M H i).n*((K H i).n*J H i)) := by
    have h₁ : x.k ≤ 2*(K H i).n := (mem_Ico.mp (mem_filter.mp hk).1).2.le
    have h₂ : x.j ≤ 2*J H i := (mem_Ico.mp (mem_filter.mp hj).1).2.le
    have h₃ : x.u ≤ 2*(sizes H i).u := (mem_Ico.mp (mem_filter.mp hu).1).2.le
    have h₄ : x.v ≤ 2*(sizes H i).v := (mem_Ico.mp (mem_filter.mp hv).1).2.le
    exact (Nat.mul_le_mul (Nat.mul_le_mul h₁ h₂) (Nat.mul_le_mul h₃ h₄)).trans (by
      simp only [M]; apply le_of_eq; ring)
  have h : (H:ℝ)/(logScale H)^20 < x.prod := Nat.lt_of_floor_lt hg
  exact h.le.trans (by exact_mod_cast ht')
namespace Tile
variable (a : Tile H i X R U j v r e)
include a
theorem Jpos : 0 < J H i := a.left.span.1
theorem Jbound : J H i ^ 2 ≤ j*v := by
  rw [sq]; exact Nat.mul_le_mul a.left.span.2.1 a.right.span.2.1
theorem nonempty : (dets U j v e).Nonempty := by
  obtain ⟨x,hx,he⟩ := mem_image.mp a.mem
  exact ⟨_,mem_image_of_mem (fun y => (Δ j v y).natAbs) (mem_filter.mpr ⟨hx,he⟩)⟩
theorem cap : 2^e.2 ≤ 4*J H i*U := by
  obtain ⟨l,hl⟩ := a.nonempty
  have hb := (a.bounds hl).2.1
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hl
  obtain ⟨_,hu,_,hv⟩ := in_plane (mem_filter.mp hx).1
  apply hb.trans
  have h₁ := Nat.mul_le_mul hu a.right.span.2.2.le
  have h₂ := Nat.mul_le_mul hv a.left.span.2.2.le
  unfold Δ
  have h := Int.natAbs_sub_le (x.1*v) (x.2*j)
  rw [Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_natCast] at h
  exact h.trans ((Nat.add_le_add h₁ h₂).trans (by unfold J; apply le_of_eq; ring))
theorem levels {s : ℕ} (hs : s ∈ r.natAbs.divisors.filter (fun l => ArithmeticFunction.moebius l ≠ 0)) :
    0 < s ∧ s ≤ r.natAbs ∧ Squarefree (s*(j*v)) := by
  obtain ⟨hm,he⟩ := mem_filter.mp hs
  obtain ⟨hd,hp⟩ := Nat.mem_divisors.mp hm
  have hc := a.toPair.units.of_dvd_right hd
  exact ⟨Nat.pos_of_mem_divisors hm,Nat.le_of_dvd (by omega) hd,
    (Nat.squarefree_mul hc.symm).mpr ⟨ArithmeticFunction.moebius_ne_zero_iff_squarefree.mp he,
      (Nat.squarefree_mul a.cop).mpr ⟨a.left.sq,a.right.sq⟩⟩⟩
theorem roughP {p : ℕ} (hp : p.Prime) (hd : p ∣ j*v) : MX48.cut H < p := by
  rcases hp.dvd_mul.mp hd with h|h
  · exact a.left.rough p (Nat.mem_primeFactors.mpr ⟨hp,h,by have := a.left.big; omega⟩)
  · exact a.right.rough p (Nat.mem_primeFactors.mpr ⟨hp,h,by have := a.right.big; omega⟩)
end Tile
end MX49
