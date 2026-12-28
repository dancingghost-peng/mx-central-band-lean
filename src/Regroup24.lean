import Axis23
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

abbrev Fib (q c : ℕ) := {u : UnitIndex q // u.c = c}

noncomputable instance fibres (q c : ℕ) : Fintype (Fib q c) :=
  Fintype.ofInjective (fun u => (⟨u.val.z.toNat, by have := u.val.low; have := u.val.high; have := u.property; omega⟩ : Fin c))
    (by
      intro a b h
      have he := congrArg Fin.val h
      change a.val.z.toNat = b.val.z.toNat at he
      exact Subtype.ext (UnitIndex.ext (a.property.trans b.property.symm)
        (by have := a.val.low; have := b.val.low; omega)))

def Klo (q x c : ℕ) :=
  ∑ u : Fib q c, (𝐞 (x*(u.val.z:ℝ)/c) : ℂ) * (𝐞 (x*(u.val.inv:ℝ)/c) : ℂ)

def term (q x c : ℕ) (H : ℝ → ℂ) :=
  Klo q x c * H (Real.log x + Real.log x - 2*Real.log c) / c

theorem regroup {H : ℝ → ℂ} {m : ℂ → ℂ} {C : ℝ} (h : MellinData H m C)
    (q x : ℕ) : Summable (fun c => term q x c H) ∧
    sumEntry q H x x = ∑' c, term q x c H := by
  let e := Equiv.sigmaFiberEquiv (@UnitIndex.c q)
  let g := fun u => geometric H x x (e u)
  have hg : Summable g := e.summable_iff.mpr (entry_summable h q x x)
  have he : (fun c => term q x c H) = fun c => ∑' u : Fib q c, g ⟨c,u⟩ := by
    funext c
    rw [tsum_fintype,term,Klo,sum_mul,sum_div]
    apply sum_congr rfl
    intro u _
    change _ = geometric H x x u.val
    rw [geometric,u.property]
  rw [he,sumEntry,← e.tsum_eq (geometric H x x)]
  exact ⟨hg.sigma,hg.tsum_sigma⟩

theorem off (q x c : ℕ) (H : ℝ → ℂ) (h : ¬(0 < c ∧ q ∣ c)) : term q x c H = 0 := by
  have hh : Klo q x c = 0 := by
    apply sum_eq_zero
    intro u _
    exact (h (u.property ▸ And.intro u.val.hc u.val.level_dvd)).elim
  simp [term,hh]

def Weil (q : ℕ) (W : ℝ) :=
  ∀ x c : ℕ, 0 < x → 0 < c → q ∣ c →
    ‖Klo q x c‖ ≤ W * c.divisors.card * Real.sqrt c * Real.sqrt (c.gcd x : ℝ)

end Estimate
end MX19
