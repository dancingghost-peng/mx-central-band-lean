import Signed51
open Finset Filter
noncomputable section
namespace MX51
open MX MX18 MX19 MX19.Estimate MX48 MX49
open scoped FourierTransform ContDiff Classical
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 18000
open Real MX19.Estimate.Spec MX50


def kern (Y : ℝ) (n : ℕ) := Y/(Y+n)^2
theorem kpos {Y : ℝ} (hy : 0 < Y) (n : ℕ) : 0 ≤ kern Y n := by unfold kern; positivity

theorem kernel_sum {Y : ℝ} (hy : 0 < Y) {d : ℕ} (hd : 0 < d)
    (S : Finset ℕ) (hs : ∀ n ∈ S, 0 < n) :
    (∑ n ∈ S, if d ∣ n then (d:ℝ)*kern Y n else 0) ≤ 1 := by
  let M := S.sup id
  let f (n : ℕ) := d*(n+1)
  let a (n : ℕ) := Y / (Y+d*n)
  have sub : S.filter (d ∣ ·) ⊆ (range M).image f := by
    intro n hn
    obtain ⟨hm,q,rfl⟩ := mem_filter.mp hn
    have he := hs _ hm
    have hp : 0 < q := Nat.pos_of_ne_zero (by intro h; simp [h] at he)
    have hh : d*q ≤ M := le_sup (f:=id) hm
    have hq : q ≤ d*q := Nat.le_mul_of_pos_left _ hd
    exact mem_image.mpr ⟨q-1,mem_range.mpr (by omega),by unfold f; rw [Nat.sub_add_cancel hp]⟩
  rw [←sum_filter]
  refine (sum_le_sum_of_subset_of_nonneg sub (fun n _ _ => mul_nonneg (by positivity) (kpos hy n))).trans ?_
  rw [sum_image (by
    intro x _ y _ he
    exact Nat.succ.inj (Nat.eq_of_mul_eq_mul_left hd he) : Set.InjOn f ↑(range M))]
  apply le_trans (b:=∑ n ∈ range M, (a n-a (n+1)))
  · apply sum_le_sum
    intro n _
    have ha : 0 < Y+d*n := by positivity
    have hb : 0 < Y+(d:ℝ)*((n:ℝ)+1) := by positivity
    unfold f kern a
    push_cast
    rw [div_sub_div _ _ ha.ne' hb.ne',show Y*(Y+(d:ℝ)*(n+1))-(Y+d*n)*Y=(d:ℝ)*Y by ring,
        ←mul_div_assoc]
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    rw [sq]
    exact mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α:=ℝ) d]) hb.le
  · rw [sum_range_sub',show a 0 = 1 by simp [a,hy.ne']]
    exact sub_le_self _ (by unfold a;positivity)

theorem gcd_sum {Y : ℝ} (hy : 0 < Y) {c : ℕ} (hc : 0 < c)
    (S : Finset ℕ) (hs : ∀ n ∈ S, 0 < n) :
    ∑ n ∈ S, (c.gcd n:ℝ)*kern Y n ≤ c.divisors.card := by
  let f (n d : ℕ) := if d ∣ n then (d:ℝ)*kern Y n else 0
  apply le_trans (b:=∑ n ∈ S, ∑ d ∈ c.divisors, f n d)
  · apply sum_le_sum
    intro n _
    have hm : c.gcd n ∈ c.divisors := Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left _ _,hc.ne'⟩
    have hn : ∀ d ∈ c.divisors, 0 ≤ f n d := by
      intro d _; unfold f; split; exact mul_nonneg (by positivity) (kpos hy n);exact le_rfl
    simpa only [f,if_pos (Nat.gcd_dvd_right c n)] using single_le_sum hn hm
  rw [sum_comm]
  exact (sum_le_sum (fun d h => kernel_sum hy (Nat.pos_of_mem_divisors h) S hs)).trans (by simp)

end MX51
