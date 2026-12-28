import Outside55
open Finset Filter
noncomputable section
namespace MX55
open MX MX19 MX19.Estimate MX48 MX49 MX50 MX53 MX54
open scoped FourierTransform ContDiff Classical
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000
open Real
variable {H W X i d t n : ℕ} {hw : 0 < W} {Q : Finset ℕ} {b : ℝ}

def slice55 (H n : ℕ) (e : Ax) := (full H n).filter fun x => key x = e
def row55 (H X q n : ℕ) (e : Ax) :=
  if Labels.lower H < n then ((slice55 H n e).card:ℝ) * residue X q n else 0
def tileSum (H X t q : ℕ) (e : Ax) := ∑ j ∈ range t, row55 H X q (j+1) e

theorem slice_eq (H n : ℕ) (e : Ax) :
    slice55 H n e = (tile H e).filter fun x => x.prod = n := by
  ext x
  rw [slice55,mem_filter,mem_filter]
  constructor
  · rintro ⟨h,rfl⟩
    obtain ⟨hp,a,b,c,d⟩ := mem_full.mp h
    have on (m : ℕ) (g : Rough (cut H) m) :
        m ∈ roughAxis H (2^Nat.log 2 m) (2*2^Nat.log 2 m) :=
      mem_filter.mpr ⟨mem_Ico.mpr ⟨Nat.pow_log_le_self 2 (by have := g.1;omega),
        by rw [←pow_succ']; exact Nat.lt_pow_succ_log_self (by decide : 1 < 2) _⟩,g⟩
    exact ⟨tile_mem.mpr ⟨⟨on _ a,on _ d⟩,on _ c,on _ b⟩,hp⟩
  rintro ⟨h,hp⟩
  obtain ⟨⟨a,b⟩,c,d⟩ := tile_mem.mp h
  exact ⟨mem_full.mpr ⟨hp,(mem_filter.mp a).2,(mem_filter.mp d).2,(mem_filter.mp c).2,
    (mem_filter.mp b).2⟩,tile_key h⟩

theorem split_card (hl : Labels.lower H < n) (ht : n ≤ H/2) :
    ((full H n \ (fixed H).rows).card:ℝ) =
      ∑ e ∈ activeTags H, ((slice55 H n e).card:ℝ) := by
  let S := full H n \ (fixed H).rows
  have he (x : Four) (h : x ∈ S) : key x ∈ activeTags H :=
    (reach_tag (mem_sdiff.mp h).1 hl ht).mp (mem_sdiff.mp h).2
  have hs (e : Ax) (h : e ∈ activeTags H) :
      S.filter (fun x => key x = e) = slice55 H n e := by
    ext x
    unfold S
    rw [mem_filter,slice55,mem_filter]
    exact ⟨fun u => ⟨(Finset.mem_sdiff.mp u.1).1,u.2⟩,fun u =>
      ⟨Finset.mem_sdiff.mpr ⟨u.1,(reach_tag u.1 hl ht).mpr (u.2.symm ▸ h)⟩,u.2⟩⟩
  have g := sum_fiberwise_of_maps_to he (fun _ => (1:ℝ))
  simp only [sum_const,nsmul_eq_mul,mul_one] at g
  exact g.symm.trans (sum_congr rfl fun e h => by rw [hs e h])

theorem line_seven (ht : n ≤ H/2) (X q : ℕ) :
    atN (fixed H) X q n 7 = -(1:ℝ)/4 * ∑ e ∈ activeTags H, row55 H X q n e := by
  by_cases h : Labels.lower H < n
  · simp only [atN,MX48.line,MX48.large,if_pos h,complement,split_card h ht,row55,
      ←sum_mul,show (7:ℕ) ≠ 0 by decide,if_false]
    ring
  simp [atN,MX48.line,MX48.large,row55,h]

theorem early_seven (ht : t ≤ H/2) (X q : ℕ) :
    early (fixed H) X t 7 q = -(1:ℝ)/4 * ∑ e ∈ activeTags H, tileSum H X t q e := by
  unfold tileSum early
  rw [sum_comm (s:=activeTags H),mul_sum]
  exact sum_congr rfl fun j hj => line_seven (show j+1 ≤ H/2 from Nat.le_trans (mem_range.mp hj) ht) X q

theorem cost_seven (ht : t ≤ H/2) (X : ℕ) (Q : Finset ℕ) :
    cost (fixed H) X t Q 7 ≤ (1:ℝ)/4 *
      ∑ e ∈ activeTags H, ∑ q ∈ Q, |tileSum H X t q e| := by
  unfold cost
  rw [sum_comm (s:=activeTags H),mul_sum]
  apply sum_le_sum
  intro q _
  rw [early_seven ht,abs_mul,show |-(1:ℝ)/4| = 1/4 by norm_num]
  exact mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by norm_num)

end MX55
