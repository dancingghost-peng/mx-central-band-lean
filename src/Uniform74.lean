import Window74
import Local74
open Finset Filter
noncomputable section
namespace MX74
open MX MX19 MX19.Estimate MX73.Shift
open MX54 (nearInt)
open Real
open scoped FourierTransform Classical ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 20000
variable {H d X M N p r h k U V w T : ℕ} {P : Finset ℕ}

open MX19.Estimate.Spec
variable {A : Finset ℕ} {α β : ℕ → ℂ}

/-- All lifts use the same X and the same two coefficient vectors. -/
def Sieve (X d r : ℕ) (P : Finset ℕ) :=
  P ⊆ Icc r (2*r) ∧ ∀ p ∈ P, Nat.Prime p ∧ ¬p ∣ d ∧ ¬p ∣ X

theorem lift74 (W : Weil42) (a : MX53.Room H) (hs : MX50.Divs H) (b : Block H M N A)
    (win : Window H M N d r) (hp : Sieve X d r P) (hc : X.Coprime d)
    (ha : ∀ n ∈ A, ‖α n‖ ≤ 1) (hb : ∀ m ∈ Icc M (2*M), ‖β m‖ ≤ 1)
    (hh : clear H M β) :
    (∑ p ∈ P, ‖inc M A α β X d p‖) ≤
      320128 * base M N d * logScale H * eps M N d r := by
  have hu : units H d P := by
    intro p h
    obtain ⟨pp,pd,_⟩ := hp.2 p h
    exact ⟨pp,(Nat.cast_le.mpr (mem_Icc.mp (hp.1 h)).2).trans (win.cutoff a),pd⟩
  have hx (p : ℕ) (h : p ∈ P) : X.Coprime (d*p) :=
    Nat.coprime_mul_iff_right.mpr ⟨hc,((hp.2 p h).1.coprime_iff_not_dvd.mpr (hp.2 p h).2.2).symm⟩
  apply (local74 W a b (win.pos_d a) win.m win.n win.pos (win.area a)
    hp.1 hx hc hu (win.save a hs) ha hb hh).trans
  unfold size
  have hh' := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (win.log_bound a) (by unfold base;positivity : 0 ≤ base M N d))
    (eps0 M N d r)
  linarith only [hh']

def Uniform (H : ℕ) : Prop := ∀ {M N d r X : ℕ} {P A : Finset ℕ} {α β : ℕ → ℂ},
    Block H M N A → Window H M N d r → Sieve X d r P → X.Coprime d →
    (∀ n ∈ A, ‖α n‖ ≤ 1) → (∀ m ∈ Icc M (2*M), ‖β m‖ ≤ 1) → clear H M β →
    (∑ p ∈ P, ‖inc M A α β X d p‖) ≤
      320128 * base M N d * logScale H * eps M N d r

theorem uniform74 (W : Weil42) : ∀ᶠ H in atTop, Uniform H := by
  filter_upwards [MX53.room53,MX50.divs] with H a hs
  intro M N d r X P A α β b win hp hc ha hb hh
  exact lift74 W a hs b win hp hc ha hb hh

end MX74
