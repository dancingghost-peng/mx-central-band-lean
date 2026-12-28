import Area37
open MeasureTheory Filter Set Real
open scoped Topology UpperHalfPlane ENNReal ContDiff
noncomputable section
namespace MX19
namespace Estimate
namespace Spec
set_option autoImplicit false
set_option maxHeartbeats 900000


def cap37 (k : ℕ) (x : ℝ) := if 0 < x then x^k else 0
theorem capMax37 (k : ℕ) (x : ℝ) : cap37 (k+1) x = max x 0 ^ (k+1) := by
  unfold cap37
  split
  next h => rw [max_eq_left h.le]
  next h => rw [max_eq_right (not_lt.mp h),zero_pow (by omega)]

theorem capCont37 (k : ℕ) : Continuous (cap37 (k+1)) := by
  simp_rw [funext (capMax37 k)]
  fun_prop

theorem capDer37 (k : ℕ) (x : ℝ) (h : x ≠ 0 ∨ k ≠ 0) :
    HasDerivAt (cap37 (k+1)) (((k:ℝ)+1)*cap37 k x) x := by
  rcases lt_trichotomy 0 x with e|e|e
  · have t := (hasDerivAt_id' x).pow (k+1)
    simp only [Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel,mul_one] at t
    rw [show cap37 k x = x^k by simp [cap37,e]]
    apply t.congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds e] with y hy
    simp [cap37,hy]
  · subst x
    obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (h.resolve_left (not_not.mpr rfl))
    rw [hasDerivAt_iff_tendsto_slope_zero,show cap37 (l+1) 0 = 0 by simp [cap37],mul_zero]
    have q : Tendsto (cap37 (l+1)) (𝓝[≠] (0:ℝ)) (𝓝 0) := by
      simpa [show cap37 (l+1) 0 = 0 by simp [cap37]] using
        ((capCont37 l).continuousAt (x:=0)).tendsto.mono_left (nhdsWithin_le_nhds (s:={0}ᶜ))
    apply q.congr'
    filter_upwards [self_mem_nhdsWithin] with y hy
    have ne : y ≠ 0 := hy
    simp only [smul_eq_mul,zero_add,cap37,lt_self_iff_false,if_false,sub_zero]
    split
    · rw [pow_succ' y l.succ,inv_mul_cancel_left₀ ne]
    simp
  rw [show cap37 k x = 0 by simp [cap37,not_lt.mpr e.le],mul_zero]
  apply (hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq
  filter_upwards [gt_mem_nhds e] with y hy
  simp [cap37,not_lt.mpr hy.le]

theorem capLip37 (k : ℕ) {a b u M : ℝ} (hu : 0 ≤ u) (ha : a < M) (hb : b < M) (hm : 0 < M) :
    |cap37 (k+1) (a-u) - cap37 (k+1) (b-u)| ≤
       |a-b| * ((k:ℝ)+1) * M^k := by
  rw [capMax37,capMax37]
  apply (abs_pow_sub_pow_le _ _ _).trans
  have q : |max (a-u) 0 - max (b-u) 0| ≤ |a-b| := by
    simpa [max_eq_left (abs_nonneg (a-b))] using (abs_max_sub_max_le_max (a-u) 0 (b-u) 0)
  rw [Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel,
    abs_of_nonneg (le_max_right (a-u) 0),abs_of_nonneg (le_max_right (b-u) 0)]
  have r : max (max (a-u) 0) (max (b-u) 0) ≤ M :=
    max_le (max_le (by linarith) hm.le) (max_le (by linarith) hm.le)
  gcongr

end Spec
end Estimate
end MX19
