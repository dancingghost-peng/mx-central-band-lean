import Geometry26
open Finset
open MeasureTheory Real FourierTransform
open scoped FourierTransform ContDiff
noncomputable section
namespace MX19
set_option autoImplicit false
set_option maxHeartbeats 2200000
open MX18
open Filter
open MX
open scoped Classical
namespace Estimate

namespace Spec
variable {q R M H X s P r j : ℕ} {D S : Finset ℕ} {Y Z t ε K B W L E : ℝ}
variable {g : Test} {v w : ℕ → ℂ}

structure Cusp (q R M j : ℕ) (hol : Bool) (ε K B W : ℝ) where
  f : Forms q
  old : OldVector f R M (price K ε M)
  bound : ∀ i ∈ f.I, ∀ n : ℕ, 0 < n →
    |f.eig i n| ≤ price K ε n * amp n hol
  ls : Drappeau f (2^j) K (allowance ε)
  weil : Weil q W
  raw : hol = false → Kernel f (4*2^j)
  cost : ∀ h, (raw h).C ≤ B*((2:ℝ)^j)^184
  h : ℝ → ℕ → ℂ

variable {hol : Bool}
theorem price_mono (hk : 0 ≤ K) (he : 0 < ε) {n : ℕ} (hn : n ≤ X) :
    price K ε n ≤ price K ε X :=
  mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
    (by exact_mod_cast hn) (by unfold allowance; positivity)) hk
theorem amp_nn (X : ℕ) (hol : Bool) : 0 ≤ amp X hol := by
  unfold amp ram
  split <;> positivity
theorem amp_mono {n : ℕ} (h : n ≤ X) (hol : Bool) : amp n hol ≤ amp X hol := by
  unfold amp ram
  split
  · exact le_rfl
  exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast h) (by norm_num)

namespace Cusp
variable (a : Cusp q R M j hol ε K B W)
theorem sieve (he : 0 < ε) (hx : 0 < X) :
    Sieve a.f.family X ((groups X).card*regular K (2^j) (allowance ε) X)
      (price K ε X * amp X hol) := by
  have hk := a.ls.hk
  apply (a.ls.dyadic hx).join (mul_nonneg (by unfold price; positivity) (amp_nn ..))
  intro i hi n hn
  have h₁ := Nat.pos_of_mem_divisors hn
  have h₂ := Nat.le_of_dvd hx (Nat.dvd_of_mem_divisors hn)
  exact (a.bound i hi n h₁).trans
    (mul_le_mul (price_mono hk he h₂) (amp_mono h₂ _) (amp_nn ..) (by unfold price;positivity))

end Cusp

end Spec

end Estimate
end MX19
