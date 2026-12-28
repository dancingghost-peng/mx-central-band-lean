import Samples23
import Connect23
open Finset
open MeasureTheory Real FourierTransform
open scoped FourierTransform ContDiff
noncomputable section
namespace MX19
set_option autoImplicit false
set_option maxHeartbeats 2200000
open MX18

open MX
variable {C : Finset Four} {Q : Finset ℕ}

structure Track23 (b : Strip23) where
  a : Profiles23
  j' : ℕ
  t : ℤ
  i : ℕ → ℤ
  i' : ℕ → ℤ
  X : a.X = b.X
  r : a.r = b.r
  v : a.v = b.v
  vd : b.v ∣ j'
  common : b.j*b.v = j'*a.u
  shift : b.r*t = (b.j:ℤ)-j'
  unit : IsCoprime b.r (b.P:ℤ)

namespace Track23
variable {b : Strip23} (t : Track23 b)
def lane (k : ℕ) (hk : k ∈ b.K) (hc : k.Coprime b.r.natAbs) : Lane where
  b := k*b.j
  B := k*t.j'
  v := b.v
  u := t.a.u
  r := b.r
  δ := k*t.t
  ι := b.ι
  hb := Nat.mul_pos (b.hk _ hk) b.hj
  hv := b.hv
  common := by rw [Nat.mul_assoc,t.common,Nat.mul_assoc]
  shift := by push_cast; linear_combination (k:ℤ)*t.shift
  unit := by
    rw [Nat.mul_assoc,Nat.cast_mul]
    exact (hc.isCoprime.symm.of_isCoprime_of_dvd_left Int.dvd_natAbs_self).mul_right t.unit
  inv := b.hι

def rawTest (d k : ℕ) := t.a.test (t.i d) (t.i' d) (Real.log (k*b.P:ℕ))
def signIndex (d : ℕ) := -(b.X:ℤ)*(t.i d*b.v-t.i' d*t.a.u)
def coeff (d k : ℕ) := dual23 (t.rawTest d k) (k*b.j) b.v b.ι (t.signIndex d)

theorem from_square {h : Cover C Q} {N : Finset ℕ} {W : ℕ → ℝ}
    (sm : Sampling23 t.a h N W) (hp : Smooth h t.a.p)
    {R : ℕ} (hr : (R:ℤ)<b.r ∨ b.r < -(R:ℤ))
    (d k : ℕ) (hk : k ∈ b.K) (hc : k.Coprime b.r.natAbs) :
    cross23 h t.a.p b.X R N W b.r k b.j t.j' (t.i d) (t.i' d) =
      ∑' l : ℤ, t.coeff d k l := by
  let s := t.lane k hk hc
  have he : s.c = k*b.P := Nat.mul_assoc _ _ _
  have hs := s.true_samples sm t.v rfl t.r b.hr (t.i d) (t.i' d)
  rw [he,t.X] at hs
  exact s.cross_poisson h t.a.p hp N W b.X hr rfl rfl (t.vd.trans (dvd_mul_left _ _))
    (t.i d) (t.i' d) (t.rawTest d k) hs.1 hs.2
end Track23
end MX19
