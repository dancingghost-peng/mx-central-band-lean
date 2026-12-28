import Budget26
import Trace26
import Continuous26
import Old26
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

def ram (X : ℕ) := (X:ℝ)^(7/64:ℝ)
def amp (X : ℕ) (hol : Bool) : ℝ := if hol then 1 else ram X
structure Geometry (X P s r H : ℕ) (D S : Finset ℕ) (Y Z : ℝ) (g : Test) where
  d : RangeData X P s H D S Y Z
  sf : Squarefree (s*P)
  large : 1 < P
  cop : P.Coprime r
  hr : 0 < r
  rough : ∀ p : ℕ, p.Prime → p ∣ P → ram X ≤ p
  short : ram X*(Real.sqrt s*(2*max Y Z)/P) ≤ 1
  size : 4*(r:ℝ)*Z ≤ (H:ℝ)^4
  width : 4*Y*Z ≤ (H:ℝ)^16
  support : ∀ i : ℤ, i ∉ intSet S → g.read (i/Y) = 0
  unit : ∀ l ∈ S, ‖g.read (l/Y)‖ ≤ 1

namespace Geometry
variable (a : Geometry X P s r H D S Y Z g)
def box (h : P ∣ q) (t : ℝ) : MX18.Box q P r Y Z D S (pshift g Y t) where
  N := H^4
  L := bits16 H
  U := D.sup fun i => i.divisors.card
  W := (D ×ˢ S).sup fun i => (i.1*i.2).divisors.card
  pos := ⟨a.d.dom.hy,a.d.dom.hz,a.hr⟩
  dvd := h
  large := a.large
  cr := a.cop
  hd i hi := ⟨(a.d.dom.left i hi).1,(a.d.dom.left i hi).2.1,
    Nat.Coprime.of_dvd_right (dvd_mul_left i X) (a.d.dom.left i hi).2.2.2,
    le_sup (f:=fun i : ℕ => i.divisors.card) hi⟩
  hs l hl := (a.d.dom.right l hl).1
  supp i hi := by
    have hh := a.support i hi
    simp only [Test.read,pshift] at hh ⊢
    split at hh <;> simp_all
  cap i hi l hl := le_sup (f:=fun i : ℕ × ℕ => (i.1*i.2).divisors.card)
    (show (i,l) ∈ D ×ˢ S from mem_product.mpr ⟨hi,hl⟩)
  hN := by simpa using a.size
  hL := a.width.trans (by exact_mod_cast (bits16_lt H).le)
include a
theorem unit_shift (t : ℝ) (l : ℕ) (hl : l ∈ S) :
    ‖(pshift g Y t).read (l/Y)‖ ≤ 1 := by
  have h := a.unit l hl
  simp only [Test.read,pshift] at h ⊢
  split <;> simp_all [Circle.norm_coe]
theorem drop (hq : 0 < q) (hol : Bool) (h : hol = true ∨ ¬ P ∣ q) :
    ∃ δ : ℕ, (δ = 1 ∨ (δ.Prime ∧ δ ∣ P ∧ ¬ δ ∣ q)) ∧
      amp X hol ≤ δ ∧ 0 < δ := by
  cases hol with
  | true => exact ⟨1,.inl rfl,by simp [amp],by decide⟩
  | false =>
    have sf := a.sf.squarefree_of_dvd (dvd_mul_left P s)
    by_contra hn
    apply h.resolve_left (by decide)
    suffices (∏ p ∈ P.primeFactors, p) ∣ q by rwa [Nat.prod_primeFactors_of_squarefree sf] at this
    apply (Nat.prod_primeFactors_dvd_iff hq.ne').mpr
    intro p hp
    obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp hp
    refine Nat.mem_primeFactors.mpr ⟨pr,?_,hq.ne'⟩
    by_contra e
    exact hn ⟨p,.inr ⟨pr,dv,e⟩,a.rough _ pr dv,pr.pos⟩
end Geometry

end Spec

end Estimate
end MX19
