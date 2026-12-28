import Window48
import Samples23
open Finset
noncomputable section
namespace MX48
open MX MX19
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

open scoped ContDiff
def bumper : ContDiffBump (0:ℝ) := ⟨1/2,1,by norm_num,by norm_num⟩
def recip (x : ℝ) := x/(x^2 + bumper x)
theorem smooth_recip : ContDiff ℝ ∞ recip := by
  have hb : ContDiff ℝ ∞ bumper := bumper.contDiff
  unfold recip
  apply contDiff_id.div ((contDiff_id.pow 2).add hb)
  intro x
  by_cases h : x = 0
  · subst x
    have hb' : bumper 0 = 1 := bumper.one_of_mem_closedBall (by simp [bumper])
    simp [hb']
  change x^2 + bumper x ≠ 0
  exact (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h) bumper.nonneg).ne'
theorem recip_nat {n : ℕ} (h : 0 < n) : recip n = (n:ℝ)⁻¹ := by
  have ha : bumper n = 0 := by
    apply bumper.zero_of_le_dist
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (Nat.cast_nonneg _)]
    change 1 ≤ (n:ℝ)
    exact_mod_cast h
  rw [recip,ha,add_zero]
  field_simp
theorem off (s : Scale) {z : ℤ} (hz : z ∉ s.span.image (fun n : ℕ => (n:ℤ))) :
    s.test.f z = 0 := by
  have hc : 2*z ≤ (s.n:ℤ) ∨ 5*(s.n:ℤ) < z := by
    by_contra! hv
    exact hz (mem_image.mpr ⟨z.toNat,mem_Icc.mpr ⟨by omega,by omega⟩,by omega⟩)
  change Complex.ofReal (s.bump z) = 0
  apply Complex.ofReal_eq_zero.mpr
  apply Scale.vanishes
  rcases hc with h|h
  · left; exact_mod_cast h
  · right; exact_mod_cast h
def profiles (H i X d u v : ℕ) (r : ℤ) : Profiles23 :=
  ⟨(Qs d).test,(N H i).test,(M H i).test,recip,smooth_recip,X,r,u,v⟩
variable {W d : ℕ} {Q : Finset ℕ}
theorem sampling (H i : ℕ) (hw : 0 < W) (X : ℕ) (k : Key)
    (hq : ∀ q ∈ Q, 1 < q) (hd : 4 ≤ (Qs d).n) (u v : ℕ) (r : ℤ) :
    Sampling23 (profiles H i X d u v r) (cover H i hw X k hq d) (N H i).span (N H i).val := by
  refine ⟨?_,fun _ _ => rfl, fun _ _ => rfl,?_,fun _ h => off _ h⟩
  · intro q hh
    have ha := (mem_Icc.mp (mem_erase.mp hh).2).1
    exact recip_nat (by omega)
  · intro q hh
    apply off (Qs d)
    intro hn
    obtain ⟨n,hmem,rfl⟩ := mem_image.mp hn
    exact hh (mem_image.mpr ⟨n,mem_erase.mpr ⟨by have := (mem_Icc.mp hmem).1; omega,hmem⟩,rfl⟩)
end MX48
