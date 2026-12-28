import Reverse26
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

set_option maxRecDepth 14000 in
theorem uniform {ε β : ℝ} (heps : 0 < ε) (hb : 0 ≤ β) (mother g : Test)
    (K B W : ℝ) (hk : 0 ≤ K) (hw : 0 ≤ W) (jp : PoissonJ) (ig : Integrable (gauss 1)) :
    ∀ᶠ H : ℕ in atTop,
    ∀ {X P s r : ℕ} {sgn : ℤ} {D S : Finset ℕ} {Y Z R₀ : ℝ} {φ : Test}
    (v : ℕ → ℂ) (l : ℤ) (cutoff : ℝ → ℂ)
    (_hR : 0 ≤ R₀) (_ax : Geometry X P s r H D S Y Z g)
    (_hv : ∀ d ∈ D, ‖v d‖ ≤ 1)
    (_loc : ∀ d ∈ D, ∀ u ∈ S, Localisation (s*P) (X*d) u φ cutoff)
    (_hφ : ∃ c : ℝ, ∀ u, φ.f u = mother.f (u+c))
    (a : Atlas (s*P) ε K B W)
    (_raw : Reverse a sgn cutoff)
    (_waves : Waves a (slack ε H) (spread ε β H) (exceptional Y Z R₀)),
    ‖seven (s*P) X sgn D S v (axisWeight g Y r l) φ‖ ≤
      (H:ℝ)^(ε+(204:ℕ)*β)*(target D X P r Y Z * exceptional Y Z R₀) := by
  filter_upwards [ready heps hb (motherFee mother),enough heps hk,
    prepare heps K B W g] with H init en pr
  obtain ⟨hH,hq,b⟩ := init
  intro X P s r sgn D S Y Z R₀ φ v l cutoff hR ax hv loc hφ a raw waves
  have hy := ax.d.dom.hy
  have hz := ax.d.dom.hz
  have he : 0 ≤ exceptional Y Z R₀ := by unfold exceptional;positivity
  have val (t : ℝ) (d : ℕ) (hd : d ∈ D) (u : ℕ) (hu : u ∈ S) :=
    assemble raw waves b he hk (Nat.mul_pos ax.d.dom.hx (ax.d.dom.left d hd).1)
      (ax.d.dom.right u hu).1 t
  have hu (i : ℕ) (hi : i ∈ S) : ‖axisWeight g Y r l i‖ ≤ 1 := by
    rw [axisWeight,Test.sample,norm_mul,Circle.norm_coe,one_mul]
    exact ax.unit i hi
  apply (at_seven (r:=r) v _ cutoff ax.d hv hu loc a.value
    (fun t d hd i hi => (val t d hd i hi).2) (fun t d hd i hi => (val t d hd i hi).1)
    (tiles _) hq hφ (fun t i => panels_zero ax en hw pr jp ig waves b he t v l i)).trans
  exact mul_le_mul_of_nonneg_right (absorb heps hH (by decide)) (by unfold target; positivity)

end Spec

end Estimate
end MX19
