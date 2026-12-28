import Bounds60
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

def Original (H : ℕ) := ∀ i : s.I, let v := s.selected i
    ∀ w ⊆ v.mask, ∀ (n : Bool) (j : Dy (v.cut H)),
      Raw (v.levelN w) v.B (factor w*v.P) (speed H^16) dust (cutoff (v.ξ (MX60.base j))) (v.sg n)

theorem dust_le {x : ℝ} (hx : 0 ≤ x) (h : x ≤ (H:ℝ)^16) :
    x^dust ≤ speed H^16 := by
  apply (Real.rpow_le_rpow hx h (by unfold dust;norm_num : 0 ≤ dust)).trans
  unfold speed dust
  rw [←Real.rpow_natCast_mul (by positivity),←Real.rpow_mul_natCast (by positivity),mul_comm]

def makeBasis (a : s.Coarse H) (h : s.Original H) : s.Basis H := by
  have hh := a.big.pos
  have hp : 1 ≤ speed H := by linarith [a.big.tiny]
  have hr : 1 ≤ (H:ℝ) := by exact_mod_cast hh
  have hd (n k : ℕ) (hk : k ≤ 16) (hn : n ≤ H^k) :
      (n.divisors.card:ℝ) ≤ speed H^16 :=
    (a.big.divisor n (hn.trans (Nat.pow_le_pow_right hh hk))).trans
      (le_self_pow₀ hp (by decide))
  refine ⟨speed H^16,dust,one_le_pow₀ hp,a.big.room (by decide),
    by unfold dust;norm_num,fun i => (s.limits a i).B.trans (pow_le_pow_right₀ hp (by decide)),
    ?_,fun i => hd _ 2 (by decide) (s.limits a i).A,?_,?_,?_,?_,h⟩
  · intro i w hw
    let v := s.selected i
    have e := s.limits a i
    have hb : v.B ≤ H := by exact_mod_cast e.B.trans (a.big.tiny_le (by decide))
    have hw' : factor w ∣ v.R := prod_primes_dvd v.R
      (fun _ hp => (prime_of_mask hw hp).1.prime)
      (fun _ hp => (prime_of_mask hw hp).2.1)
    apply hd _ 8 (by decide)
    exact (Nat.mul_le_mul hb (Nat.mul_le_mul
      ((Nat.le_of_dvd v.posR hw').trans e.R) e.P)).trans (by ring_nf;try exact le_rfl)
  · intro i d hd'
    let v := s.selected i
    have e := s.limits a i
    have htop : (d:ℝ) ≤ 2*v.topD := ((v.label_band.2 _ hd').2).trans
      (by gcongr;exact v.heightZ (s.live_props i).1)
    have ht : (d:ℝ) ≤ (H:ℝ)^6 := by
      rw [pow_succ']
      exact htop.trans (mul_le_mul (by linarith [a.big.large.big]) e.top
        (by unfold Lane.topD;positivity) (by positivity))
    apply hd _ 8 (by decide)
    exact (Nat.mul_le_mul e.A (show d ≤ H^6 by exact_mod_cast ht)).trans (by rw [←pow_add])
  · exact fun i l hl => hd _ 10 (by decide) ((mem_Icc.mp hl).2.trans (s.limits a i).F)
  · intro i
    exact dust_le (by unfold Lane.topD;positivity)
      ((s.limits a i).top.trans (pow_le_pow_right₀ hr (by decide)))
  · intro i
    exact dust_le (by positivity) (by exact_mod_cast
      ((s.limits a i).F.trans (Nat.pow_le_pow_right hh (by decide : 10 ≤ 16))))
end Scene
end MX60
