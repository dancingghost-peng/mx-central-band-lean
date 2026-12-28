import Inv32
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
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
open Set

open scoped Topology
/-- A simultaneous limit, with an arbitrary exhausting sequence of finite
spectral sets and symmetric cutoffs on the continuous lines. -/
def Limit32 {ι : Type} {N : ℕ} (f : ι → ℂ) (g : DivAt N → ℝ → ℂ) (z : ℂ) : Prop :=
  ∃ S : ℕ → Finset ι, Tendsto S atTop atTop ∧
    Tendsto (fun n => (∑ i ∈ S n, f i) +
        ∑ m, ∫ u in -(n:ℝ)..(n:ℝ), g m u) atTop (𝓝 z)

theorem remove32 {ι : Type} {N : ℕ} {f : ι → ℂ} {g : DivAt N → ℝ → ℂ} {z : ℂ}
    (p : Limit32 f g z) (h : ∀ m, Integrable (g m)) :
    Truncated32 f (z - ∑ m, ∫ u, g m u) := by
  obtain ⟨S,t,l⟩ := p
  have d : Tendsto (fun n : ℕ => ∑ m, ∫ u in -(n:ℝ)..(n:ℝ), g m u)
      atTop (𝓝 (∑ m, ∫ u, g m u)) :=
    tendsto_finsetSum _ (fun m _ =>
      intervalIntegral_tendsto_integral (h m) (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop) tendsto_natCast_atTop_atTop)
  refine ⟨S,t,?_⟩
  simpa only [add_sub_cancel_right] using l.sub d

namespace Modes31
variable {q : ℕ} (a : Modes31 q false)

def Direct32 : Prop :=
  ∀ h : ℂ → ℂ, Adm31 h → ∀ x y : ℕ, 0 < x → 0 < y →
    Limit32 (fun i => h (order (a.e i)) * (a.rho i x * star (a.rho i y)))
      (fun (m : DivAt q) u => h u * unitLine q m u x * star (unitLine q m u y))
      ((if x=y then ∫ u, mu31 h u else 0) + geometricSide q (classic 1) (bessel31 h) x y)

theorem direct32 {Z : ℝ} (hz : lower113 Z) (b : a.Direct32) : a.Pos32 := by
  let w := fun (_ : DivAt q) (_ : ℝ) => (1:ℂ)
  have hw : ∀ m u, ‖w m u‖ = 1 := fun _ _ => norm_one
  refine ⟨w,hw,fun h hh x y hx hy => ?_⟩
  simp_rw [term31 hw]
  exact remove32 (b h hh x y hx hy) (pos_line32 hz hh hx hy)
end Modes31

namespace Sources31
variable (a : Sources31) {N : ℕ} {sg : ℤ}

def Reverse32 (N : ℕ) (sg : ℤ) : Prop :=
  ∀ H : ℝ → ℂ, (∃ p : Test, ∀ x, H (Real.exp x) = p.f x) →
    ∀ x y : ℕ, 0 < x → 0 < y →
    Limit32 (fun v : a.Roster N sg => a.whole H 0 x y v)
      (densityLine N H sg 0 x y) (geometricSide N (klSigned sg) H x y)

theorem reverse32 (sf : Squarefree N) (hs : sg=1 ∨ sg= -1)
    (b : a.Reverse32 N sg) : a.BK319 N sg := by
  let w := fun (_ : DivAt N) (_ : ℝ) => (1:ℂ)
  have hw : ∀ m u, ‖w m u‖ = 1 := fun _ _ => norm_one
  refine ⟨w,hw,fun H h x y hx hy => ?_⟩
  obtain ⟨p,hc⟩ := h
  obtain ⟨Z,hz⟩ := a.zeta
  simp_rw [term31 hw]
  exact restore32 (remove32 (b H ⟨p,hc⟩ x y hx hy) (inv_line32 hz hs p hc hx hy 0))
    (a.inverse_abs32 sf hs p hc hx hy 0)

end Sources31
end Spec

end Estimate
end MX19
