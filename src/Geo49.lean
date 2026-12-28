import Budget49
import Count49
open Finset Filter
noncomputable section
namespace MX49
open MX MX19 MX18 MX48
open scoped Classical ContDiff
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
variable {H i X R U j v : ℕ} {r : ℤ} {e : ℤ × ℕ}
open MX19.Estimate MX19.Estimate.Spec MX19.Bands23 MX19.Track23
open Real
namespace Tile
variable (a : Tile H i X R U j v r e) {d n m : ℕ} {b : ℝ}

include a in
theorem geo (p : Lengths H i X d U j v n r b) (A : Bands23) (hm : m ≤ n)
    {s : ℕ} (hs : s ∈ r.natAbs.divisors.filter (fun l => ArithmeticFunction.moebius l ≠ 0)) :
    Geometry X (j*v) s r.natAbs H (dets U j v e) (shells (duals n) m) (2^m) (2^e.2)
      A.band.dual := by
  obtain ⟨ha,hb,hc⟩ := a.levels hs
  have hh : (2:ℝ)^m ≤ 2^n := pow_le_pow_right₀ (by norm_num) hm
  have hg : (j*v).Coprime X := a.left.cop.mul_left a.right.cop
  have ht := a.capR
  have hv : (0:ℝ) ≤ ram X := by unfold ram; positivity
  have hk := a.Jpos
  have hy : (0:ℝ) < 4*J H i*U := (by positivity : (0:ℝ) < 2^e.2).trans_le ht
  refine ⟨⟨⟨p.hx,by have := a.positive; omega,ha,by positivity,by positivity,?_,?_,?_⟩,
    p.shift,hg,(Nat.mul_le_mul_right _ hb).trans p.height⟩,hc,a.positive,a.toPair.units,a.toPair.rpos,
    fun l hl hd => p.root.trans (a.roughP hl hd).le,?_,?_,?_,?_,?_⟩
  · intro l hl
    obtain ⟨h₀,_,h₁,h₂⟩ := a.bounds hl
    exact ⟨h₀,by exact_mod_cast h₁.le,h₁.le.trans ((Nat.mul_le_mul_left 2 a.cap).trans p.keep),
      hg.mul_right h₂⟩
  · intro l hl
    obtain ⟨hu,_,hl'⟩ := mem_filter.mp hl
    exact ⟨(mem_Icc.mp hu).1,hl'.le,(mem_Icc.mp hu).2.trans p.other⟩
  · apply le_trans _ p.col
    have hd : ((dets U j v e).card:ℝ) ≤ (2*(U:ℝ))^2 := by exact_mod_cast card_plane
    gcongr
  · apply le_trans _ p.ramified
    have h : (s:ℝ) ≤ r.natAbs := by exact_mod_cast hb
    gcongr
  · apply le_trans _ p.lower
    gcongr
  · apply le_trans _ p.width
    gcongr
  · intro l hl
    rw [Test.dual_read,A.axis_support hm (sides_out n) l hl,star_zero]
  · intro l hl
    rw [Test.dual_read,norm_star]
    rw [← shifted_norm A.band ((2:ℝ)^m) 0]
    exact A.amplitude m 0 l (mem_Icc.mp (mem_filter.mp hl).1).1
end Tile
end MX49
