import Rates25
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

inductive Leaf (X P s r : ℕ) (D S : Finset ℕ) (Y Z : ℝ) {H : ℕ} (ε K B W : ℝ) (g : Test) (L E : ℝ) (j : ℕ) (t V : ℝ) (v w : ℕ → ℂ) :
    (ℕ → ℕ → ℂ) → Prop
  | keep {q M R : ℕ} {p : Test} {C : ℝ} {omega₀ : ℝ} {f : NewLevel q}
      {bx : MX18.Box q P r Y Z D S p} {c : ℕ → ℕ → ℂ} {h : ℕ → ℂ}
      (lev : q*R = s*P) (ht : f.T ≤ 4*2^j)
      (weil : Weil q W) (bk : f.C ≤ B*((2:ℝ)^j)^184)
      (bn : bx.N ≤ H^4) (sl : bx.L = bits16 H)
      (ud : bx.U = D.sup (fun i => i.divisors.card))
      (wd : bx.W = (D ×ˢ S).sup (fun i => (i.1*i.2).divisors.card))
      (shift : p = pshift g Y omega₀) (hw' : 1+|omega₀| ≤ V)
      (a : ℤ) (hw : w = axisWeight p Y r a)
      (amp : ∀ l ∈ S, ‖p.read (l/Y)‖ ≤ 1)
      (old : Old f.I M R C c)
      (hh : ∀ i ∈ f.I, Wave (slack ε H) L E t j (h i))
      (oc : C ≤ charge ε K H M) (hm : M ≤ H^16) :
      Leaf X P s r D S Y Z (H:=H) ε K B W g L E j t V v w (matrix (core f) M c h)
  | small {q M R δ : ℕ} {C A J C₀ : ℝ} {f : Family q}
      {c : ℕ → ℕ → ℂ} {h : ℕ → ℂ}
      (ls : Sieve f X C A) (nn : 0 ≤ C)
      (u : Layer q X P s R M D δ)
      (old : Old f.I M R C₀ c)
      (hh : ∀ i ∈ f.I, Wave (slack ε H) L E t j (h i))
      (oc : C₀ ≤ charge ε K H M) (hm : M ≤ H^16) (sc : C ≤ charge ε K H X*((2:ℝ)^j)^2)
      (uh : A ≤ charge ε K H X*J) (jn : 0 ≤ J) (hj : J ≤ δ) (hd : 0 < δ)
      (hp : J*(Real.sqrt s*(2*max Y Z)/P) ≤ 1) :
      Leaf X P s r D S Y Z (H:=H) ε K B W g L E j t V v w (matrix f M c h)
  | eis {M : ℕ} {C : ℝ} {u : ℕ → ℂ} {h : ℂ}
      (ei : Eisenstein M (s*P) C u) (hm : 0 < M) (hm' : M ∣ s*P)
      (hh : Wave (slack ε H) L E t j h) (hC : 0 ≤ C) (hc : C ≤ charge ε K H (s*P)*2^j) :
      Leaf X P s r D S Y Z (H:=H) ε K B W g L E j t V v w (eisMat (fun n => h*u n) u)




variable {X P s r H j : ℕ} {D S : Finset ℕ} {Y Z ε K B W V L E t : ℝ}
variable {g : Test} {v w : ℕ → ℂ} {A : ℕ → ℕ → ℂ}
theorem Leaf.make (jp : PoissonJ) (ig : Integrable (gauss 1)) (hw : 0 ≤ W)
    (a : Ready H ε K B W g) (b : Budget H (slack ε H) L) (he : 0 ≤ E)
    (d : RangeData X P s H D S Y Z)
    (p : Leaf X P s r D S Y Z (H:=H) ε K B W g L E j t V v w A) :
    ∃ fee, Source X P s r D S Y Z b he j t V v w A fee := by
  have hx := d.hx.trans (pow_le_pow_right₀ a.up (by decide : 4 ≤ 16))
  cases p with
  | keep lev ht weil bk bn sl ud wd shift hw' z w' amp old hh oc hm =>
    obtain ⟨kd⟩ := kernel_from_test b.sml d (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n:=j))
      ht jp ig hw weil bk a.base a.weil a.length bn sl ud wd
    exact ⟨_,.keep lev kd shift hw' a.band z w' amp old hh (oc.trans (a.rate _ hm)) hm⟩
  | small ls nn u old hh oc hm sc uh jn hj hd hp =>
    have hl : charge ε K H X ≤ (slack ε H)^4 :=
      (a.rate X hx).trans (by simpa using pow_le_pow_right₀ b.up (by decide : 1 ≤ 4))
    exact ⟨_,.small ls nn u old hh (oc.trans (a.rate _ hm)) hm
      (sc.trans (mul_le_mul_of_nonneg_right hl (by positivity)))
      (uh.trans (mul_le_mul_of_nonneg_right (a.rate _ hx) jn)) hj hd hp⟩
  | eis ei hm hm' hh hC hc =>
    exact ⟨_,.eis ei hm hm' hh hC (hc.trans
      (mul_le_mul_of_nonneg_right (a.rate _ d.size) (by positivity)))⟩

end Estimate
end MX19
