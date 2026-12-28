import Operator24
import Height24
import Target24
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

inductive Input (X P s r : ℕ) (D S : Finset ℕ) (Y Z H : ℝ) {m : ℕ} (e : Schedule m) (j : ℕ) (t : ℝ) (v w : ℕ → ℂ) :
    (ℕ → ℕ → ℂ) → ℝ → Prop
  | keep {q M R : ℕ} {p : Test} {C κ : ℝ} {f : NewLevel q}
      {bx : MX18.Box q P r Y Z D S p} {c : ℕ → ℕ → ℂ} {h : ℕ → ℂ}
      (lev : q*R = s*P) (uk : RawKeep f bx X κ)
      (a : ℤ) (hw : w = axisWeight p Y r a)
      (amp : ∀ l ∈ S, ‖p.read (l/Y)‖ ≤ 1)
      (old : Old f.I M R C c)
      (hh : ∀ i ∈ f.I, Oscillator j e.n (e.top t) (h i))
      (caps : nOld M X * (C^2*κ) ≤ H) :
      Input X P s r D S Y Z H e j t v w (matrix (core f) M c h)
        (e.decay t j * invoice q M X (oldFee C R) (retainFee f bx 1 X))
  | small {q M R δ : ℕ} {C U C₀ : ℝ} {f : Family q}
      {c : ℕ → ℕ → ℂ} {h : ℕ → ℂ}
      (ls : Sieve f X C U) (nn : 0 ≤ C)
      (u : Layer q X P s R M D δ)
      (old : Old f.I M R C₀ c)
      (hh : ∀ i ∈ f.I, Oscillator j e.n (e.top t) (h i))
      (caps : nOld M X * (C₀^2*(C*thinFee U Y Z δ s P)) ≤ H) :
      Input X P s r D S Y Z H e j t v w (matrix f M c h)
        (e.decay t j * invoice q M X (oldFee C₀ R) (lsFee q C U D S v w X))
  | eis {M : ℕ} {C V : ℝ} {u : ℕ → ℂ} {h : ℂ}
      (E : Eisenstein M (s*P) C u) (hm : 0 < M) (hm' : M ∣ s*P)
      (hh : Oscillator j e.n (e.top t) h) (hC : 0 ≤ C) (hV : 0 ≤ V)
      (td : ∀ d ∈ D, C*M.divisors.card*(X*d).divisors.card ≤ V)
      (tl : ∀ l ∈ S, C*M.divisors.card*l.divisors.card ≤ V)
      (caps : V^2*(s*P).divisors.card ≤ H) :
      Input X P s r D S Y Z H e j t v w (eisMat (fun n => h*u n) u) (eCost D S P s w (e.decay t j) V)


theorem Input.make {X P s r j m : ℕ} {D S : Finset ℕ} {Y Z H t fee : ℝ} {e : Schedule m}
    {v w : ℕ → ℂ} {A : ℕ → ℕ → ℂ} (h : Input X P s r D S Y Z H e j t v w A fee) :
    Piece X P s r D S Y Z H (e.decay t j) v w A fee := by
  cases h with
  | keep lev uk a eq amp old hh caps =>
    exact .keep lev uk a eq amp old (fun i hi => (hh i hi).decay) caps
  | small ls nn u old hh caps =>
    exact .small ls nn u old (fun i hi => (hh i hi).decay) caps
  | eis E hm hm' hh hC hV td tl caps =>
    exact .eis E hm hm' hh.decay hC hV td tl caps

end Estimate
end MX19
