import Side60
open Finset Filter
noncomputable section
namespace MX60
open MX59 MX49
open MX MX18 MX19 MX19.Estimate MX19.Estimate.Spec MX58
open scoped FourierTransform ContDiff Classical SchwartzMap
open Real MeasureTheory FourierTransform
set_option autoImplicit false
set_option maxHeartbeats 5400000
set_option maxRecDepth 18000
namespace Scene
variable (s : Scene) {H : ℕ}

def makeCounts (a : s.Coarse H) {z : ℝ} (hs : (s.S.card:ℝ) ≤ 2*(H:ℝ)^z)
    (hr : (s.R:ℝ) ≤ (H:ℝ)^z) : s.Counts H z := by
  let t := ⌊speed H^3⌋₊
  have h := a.big.tiny
  have hh := a.big.pos
  have hp : 1 ≤ speed H := by linarith
  have ht : speed H ≤ speed H^3 := le_self_pow₀ hp (by decide)
  have h₀ : 2 ≤ t := Nat.le_floor (by push_cast;linarith)
  refine ⟨t,h₀,hs,hr,?_,Nat.le_floor (s.sides a),fun b hb => Nat.le_floor (s.stamps_le a b hb),?_,?_⟩
  · intro j hj l hl _
    have ht' : j-l+(l-j) ≤ H^2 := by have := a.short j hj;have := a.short l hl;omega
    exact Nat.le_floor ((a.big.divisor _
      (ht'.trans (Nat.pow_le_pow_right hh (by decide)))).trans ht)
  · intro i
    let v := s.selected i
    have e := s.limits a i
    have hd := a.big.dy (e.F.trans (Nat.pow_le_pow_right hh (by decide)))
    have hm : ((2^v.mask.card:ℕ):ℝ) ≤ speed H :=
      (Nat.cast_le.mpr (mask_count v.R v.B v.posR)).trans
        (a.big.divisor _ (e.R.trans (Nat.pow_le_pow_right hh (by decide))))
    apply Nat.le_floor
    rw [Lane.width,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat]
    exact (mul_le_mul (by linarith : (2:ℝ) ≤ speed H) (mul_le_mul hd hm (by positivity)
      (by linarith)) (by positivity) (by linarith)).trans (by ring_nf;try exact le_rfl)
  · have ho : 1 ≤ (t:ℝ) := by exact_mod_cast (by omega : 1 ≤ t)
    have hu : (t:ℝ) ≤ speed H^3 := Nat.floor_le (by positivity)
    calc
      _ ≤ 6*(t:ℝ)^6 := by
        have he : (t:ℝ)^5 ≤ (t:ℝ)^6 := pow_le_pow_right₀ ho (by decide)
        linarith
      _ ≤ speed H*(speed H^3)^6 := by gcongr
      _ = speed H^19 := by ring
      _ ≤ T H := a.big.small (by decide)
end Scene
end MX60
