import Phase80
import Finish80
open Finset Filter
noncomputable section
namespace MX80
open MX Real MX79
open ArithmeticFunction
open MX53 (tau tn)
open MX76 (U Env slack76 environs)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
variable {H X M N m n p q r g t a b l u i j d : ℕ}
variable {P Q S : Finset ℕ} {G A B : ℝ} {c f : ℕ → ℝ}

open scoped FourierTransform
def waves (T : MX18.Test) (X q d p r : ℕ) (i : ℤ) :=
  (((q.lcm d:ℝ):ℂ)⁻¹ * 𝓕 T.f (i/(q.lcm d:ℝ))) *
    ((𝐞 ((i:ℝ)*X/(p*(q.lcm d:ℝ))):ℂ) *
      (𝐞 ((i:ℝ)*X*gap q d p r*inverse q d p r/(p*right q d:ℝ)):ℂ))

def sideKernel (H X M N : ℕ) (B : ℝ) (k : ℕ) (hm : 0<M) : Kernel := fun q d p r =>
  mark q d p r * (∑ i ∈ liveHz (radius H M (q.lcm d) (gain H N B k)),
    waves (MX79.test H M hm) X q d p r i).re

theorem prime_ok (hp : p ∈ usable X q N b) : p.Prime :=
  (mem_filter.mp (mem_filter.mp hp).1).2

theorem agree (H : ℕ) (k : ℕ) (hm : 0<M) (hs : Q ⊆ MX48.moduli H X B) :
    admits H X N b Q (atom H X M N B k hm) (sideKernel H X M N B k hm) 0 := by
  intro q hq d hd _ p hp r hr hn
  have ha := prime_ok hp
  have hb := prime_ok hr
  have hpr := (Nat.coprime_primes hb ha).mpr hn.symm
  have hq' := Nat.zero_lt_one.trans (MX48.moduli_gt H X B q (hs hq))
  have hd' := Nat.zero_lt_one.trans (MX48.moduli_gt H X B d (hs hd))
  have hx := (mem_filter.mp (hs hq)).2.2.1
  have hy := (mem_filter.mp (hs hd)).2.2.1
  unfold atom sideKernel packet
  by_cases hc : (r:ZMod (q.gcd d)) = p
  · simp only [MX19.freqTerm,translate hq' hd' hx hy (p_unit hp) (p_unit hr) hpr ha.pos hc,
      waves,sub_self,abs_zero,le_refl]
  simp [mark,hc]

theorem exact_grid (H : ℕ) (k : ℕ) (hm : 0<M) (hs : Q ⊆ MX48.moduli H X B)
    (w : Chart H X t M N b Q f) (hc : ∀ q ∈ Q, |c q| ≤ 1) :
    finiteSum H X M N b B k hm Q c = grid H X N b Q c (sideKernel H X M N B k hm) := by
  have hh := bound_grid w.window le_rfl (agree H k hm hs) hc
  rw [mul_zero,mul_zero,abs_nonpos_iff,sub_eq_zero] at hh
  exact hh

end MX80

