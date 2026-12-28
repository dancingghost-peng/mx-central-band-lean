import Band25
import Branch25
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

inductive Source (X P s r : ℕ) (D S : Finset ℕ) (Y Z : ℝ) {H : ℕ} {U L E : ℝ} (b : Budget H U L) (he : 0 ≤ E) (j : ℕ) (t V : ℝ) (v w : ℕ → ℂ) :
    (ℕ → ℕ → ℂ) → ℝ → Prop
  | keep {q M R : ℕ} {p : Test} {C : ℝ} {g : Test} {omega₀ : ℝ} {f : NewLevel q}
      {bx : MX18.Box q P r Y Z D S p} {c : ℕ → ℕ → ℂ} {h : ℕ → ℂ}
      (lev : q*R = s*P) (uk : KernelData H X U (2^j) f bx)
      (shift : p = pshift g Y omega₀) (hw' : 1+|omega₀| ≤ V) (cg : bandC g ≤ U)
      (a : ℤ) (hw : w = axisWeight p Y r a)
      (amp : ∀ l ∈ S, ‖p.read (l/Y)‖ ≤ 1)
      (old : Old f.I M R C c)
      (hh : ∀ i ∈ f.I, Wave U L E t j (h i))
      (oc : C ≤ U) (hm : M ≤ H^16) :
      Source X P s r D S Y Z b he j t V v w (matrix (core f) M c h)
        ((b.plan E he).decay t j * invoice q M X (oldFee C R) (retainFee f bx 1 X))
  | small {q M R δ : ℕ} {C A J C₀ : ℝ} {f : Family q}
      {c : ℕ → ℕ → ℂ} {h : ℕ → ℂ}
      (ls : Sieve f X C A) (nn : 0 ≤ C)
      (u : Layer q X P s R M D δ)
      (old : Old f.I M R C₀ c)
      (hh : ∀ i ∈ f.I, Wave U L E t j (h i))
      (oc : C₀ ≤ U) (hm : M ≤ H^16) (sc : C ≤ U^4*((2:ℝ)^j)^2)
      (uh : A ≤ U*J) (hj : J ≤ δ) (hd : 0 < δ)
      (hp : J*(Real.sqrt s*(2*max Y Z)/P) ≤ 1) :
      Source X P s r D S Y Z b he j t V v w (matrix f M c h)
        ((b.plan E he).decay t j * invoice q M X (oldFee C₀ R) (lsFee q C A D S v w X))
  | eis {M : ℕ} {C : ℝ} {u : ℕ → ℂ} {h : ℂ}
      (ei : Eisenstein M (s*P) C u) (hm : 0 < M) (hm' : M ∣ s*P)
      (hh : Wave U L E t j h) (hC : 0 ≤ C) (hc : C ≤ U*2^j) :
      Source X P s r D S Y Z b he j t V v w (eisMat (fun n => h*u n) u) (eCost D S P s w ((b.plan E he).decay t j) (U*2^j*U*U))



variable {X P s r H j : ℕ} {D S : Finset ℕ} {Y Z U L E t fee : ℝ}
variable {b : Budget H U L} {he : 0 ≤ E} {v w : ℕ → ℂ} {A : ℕ → ℕ → ℂ}
structure RangeData (X P s H : ℕ) (D S : Finset ℕ) (Y Z : ℝ) : Prop where
  dom : Domain X P s D S Y Z
  hx : X ≤ H^4
  cp : P.Coprime X
  size : s*P ≤ H^16

theorem Source.build (d : RangeData X P s H D S Y Z) (z : Plane)
    (h : Source X P s r D S Y Z b he j t (freq z t) v w A fee) :
    Input X P s r D S Y Z ((b.plan E he).raw z t j) (b.plan E he) j t v w A fee := by
  have ht : 1 ≤ (2:ℝ)^j := one_le_pow₀ (by norm_num)
  have hv := freq_ge z t
  have hh : 1 ≤ H := Nat.pos_of_ne_zero (by
    intro h; have := d.hx; rw [h] at this; norm_num at this; have := d.dom.hx; omega)
  have hx := d.hx.trans (pow_le_pow_right₀ hh (by decide : 4 ≤ 16))
  have hu := b.up
  cases h with
  | keep lev uk shift hw' cg a hw amp old h oc hm =>
    obtain ⟨base⟩ := uk.basic shift hw' cg
    obtain ⟨raw⟩ := base.raw b.sml d.dom ht hv d.hx d.cp
    exact .keep lev raw a hw amp old (fun i hi => b.osc he (h i hi))
      (keep_cap b.sml ht hv hm hx old.nn oc)
  | small ls nn u old h oc hm sc uh hj hd hp =>
    have ha := ls.nn
    have hy := d.dom.hy
    have hz := d.dom.hz
    exact .small ls nn u old (fun i hi => b.osc he (h i hi))
      (small_cap b.sml ht hv hm hx old.nn oc (by unfold thinFee; positivity) nn sc
        (thin_cap hu uh hj hd hy hz hp))
  | eis ei hm hm' h hC hc =>
    have h₀ := b.sml.tau ((Nat.le_of_dvd (Nat.mul_pos d.dom.hs d.dom.hp) hm').trans d.size)
    refine .eis ei hm hm' (b.osc he h) hC (by positivity) ?_ ?_ (eis_cap b.sml ht hv d.size)
    · intro i hi
      have h₁ := b.sml.tau ((Nat.mul_le_mul d.hx ((d.dom.left i hi).2.2.1.trans d.hx)).trans
        (by rw [← pow_add]; exact pow_le_pow_right₀ hh (by decide : 4+4 ≤ 16)))
      gcongr
    · intro i hi
      have h₁ := b.sml.tau ((d.dom.right i hi).2.2.trans hx)
      gcongr

end Estimate
end MX19
