import Fixed81
import Shared80
open Finset Filter
noncomputable section
namespace MX81
open MX Real MX79
open MX80
open scoped FourierTransform ComplexConjugate
open MX53 (tau tn)
open MX76 (Env slack76 environs)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
variable {H X M N m n p q r g t a b k s w v l u i j d : ℕ}
variable {P Q S : Finset ℕ} {G A B U : ℝ} {c f : ℕ → ℝ}


def fixedSide (H X M N : ℕ) (B : ℝ) (k : ℕ) (hm : 0<M) : Kernel := fun q d p r =>
  mark q d p r * (∑ i ∈ liveHz (spanHz H N B k),
    waves (MX79.test H M hm) X q d p r i).re

theorem fixed_agree (H : ℕ) (k : ℕ) (hm : 0<M) (hs : Q ⊆ MX48.moduli H X B) :
    admits H X N b Q (fixedAtom H X M N B k hm) (fixedSide H X M N B k hm) 0 := by
  intro q hq d hd _ p hp r hr hn
  have ha := prime_ok hp
  have hb := prime_ok hr
  have hpr := (Nat.coprime_primes hb ha).mpr hn.symm
  have hq' := Nat.zero_lt_one.trans (MX48.moduli_gt H X B q (hs hq))
  have hd' := Nat.zero_lt_one.trans (MX48.moduli_gt H X B d (hs hd))
  have hx := (mem_filter.mp (hs hq)).2.2.1
  have hy := (mem_filter.mp (hs hd)).2.2.1
  unfold fixedAtom fixedSide packet
  by_cases hc : (r:ZMod (q.gcd d)) = p
  · simp only [MX19.freqTerm,translate hq' hd' hx hy (p_unit hp) (p_unit hr) hpr ha.pos hc,
      waves,sub_self,abs_zero,le_refl]
  simp [mark,hc]

theorem fixed_grid (H : ℕ) (k : ℕ) (hm : 0<M) (hs : Q ⊆ MX48.moduli H X B)
    (w : Chart H X t M N b Q f) (hc : ∀ q ∈ Q, |c q| ≤ 1) :
    fixedSum H X M N b B k hm Q c = grid H X N b Q c (fixedSide H X M N B k hm) := by
  have hh := bound_grid w.window le_rfl (fixed_agree H k hm hs) hc
  rw [mul_zero,mul_zero,abs_nonpos_iff,sub_eq_zero] at hh
  exact hh




theorem fixed_red (B : ℝ) (sw : SW) (hk : 4≤k) :
    ∀ᶠ H : ℕ in atTop, ∀ {X t : ℕ} {Q : Finset ℕ},
      H ≤ X → X < 2*H → Q ⊆ MX48.moduli H X B → t ≤ H/2 →
      2 * (H/logScale H^(9/4:ℝ)) < drift H X t Q →
      ∃ M N b f, ∃ hm : 0<M, ∃ S ∈ (PrimeBand N b).powerset,
        Chart H X t M N b Q f ∧ spanHz H N B k < (N:ℝ)^2 ∧
        (H:ℝ)*N/logScale H^(313:ℝ) <
          4*grid H X N b Q (signQ X t (PrimeBand N b) f) (mask S (fixedSide H X M N B k hm)) := by
  filter_upwards [fixed_obstruction B sw (by omega : 0<k),stages B,widen_small k B] with H he h hl
  intro X t Q hx hu hq ht hd
  obtain ⟨M,N,b,f,hm,w,ha⟩ := he hx hu hq ht hd
  rw [fixed_grid H k hm hq w (fun q _ => sign_unit X t (PrimeBand N b) f q)] at ha
  obtain ⟨S,hs,hb⟩ := choose_mask ha
  exact ⟨M,N,b,f,hm,S,hs,w,strict_span h w hk hl,hb⟩

theorem fixed_second (B : ℝ) (sw : SW) (hk : 4≤k) :
    ∀ᶠ H : ℕ in atTop, ∀ {X t : ℕ} {Q : Finset ℕ},
      H ≤ X → X < 2*H → Q ⊆ MX48.moduli H X B → t ≤ H/2 →
      2 * (H/logScale H^(9/4:ℝ)) < drift H X t Q →
      ∃ M N b f, ∃ hm : 0<M, ∃ S ∈ (PrimeBand N b).powerset,
        Chart H X t M N b Q f ∧ spanHz H N B k < (N:ℝ)^2 ∧
        ((H:ℝ)*N/logScale H^(313:ℝ))^2 <
          16*((H:ℝ)*V H B^2 * second H X N b Q (mask S (fixedSide H X M N B k hm))) := by
  filter_upwards [fixed_red B sw hk,stages B] with H he h
  intro X t Q hx hu hq ht hd
  obtain ⟨M,N,b,f,hm,S,hS,w,hv,ha⟩ := he hx hu hq ht hd
  refine ⟨M,N,b,f,hm,S,hS,w,hv,?_⟩
  have hl := h.room.pos
  apply lt_of_lt_of_le (pow_lt_pow_left₀ ha (by positivity) (by decide : 2 ≠ 0))
  rw [mul_pow,show (4:ℝ)^2=16 by norm_num]
  exact mul_le_mul_of_nonneg_left
    ((second_cs H X N b _ (fun q _ => sign_unit X t (PrimeBand N b) f q)).trans
      (mul_le_mul_of_nonneg_right (countV h hq) (second_pos ..))) (by norm_num)
end MX81

