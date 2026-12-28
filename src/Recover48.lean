import Glue48
import Sampling48
import Table23
open Finset
noncomputable section
namespace MX48
open MX MX19
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

open Filter MX18 MX19.Estimate MX19.Estimate.Spec
open Bands23 Track23
variable {I : Type} [NormedAddCommGroup I] [NormedSpace ℝ I]
def amplify (p : Test) (c : ℝ) : Test where
  f x := (c:ℂ)*p.f x
  sm := contDiff_const.mul p.sm
  cp := p.cp.mul_left
def amp48 (H i d : ℕ) := ((Qs d).n / ((M H i).n:ℝ))^2
def normalized (H i X d u v : ℕ) (r : ℤ) : Profiles23 :=
  {profiles H i X d u v r with N := amplify (N H i).test (amp48 H i d)}
theorem normalized_sampling {W d : ℕ} {Q : Finset ℕ} (H i : ℕ) (hw : 0 < W)
    (X : ℕ) (k : Key) (hq : ∀ q ∈ Q, 1 < q) (hd : 4 ≤ (Qs d).n) (u v : ℕ) (r : ℤ) :
    Sampling23 (normalized H i X d u v r) (cover H i hw X k hq d)
      (N H i).span (fun n => amp48 H i d * (N H i).val n) := by
  have h := sampling H i hw X k hq hd u v r
  refine ⟨h.inv,h.Qeq,?_,h.Qoff,?_⟩
  · intro n _
    rw [Complex.ofReal_mul]; rfl
  · intro n hn
    change (amp48 H i d:ℂ) * (profiles H i X d u v r).N.f n = 0
    rw [h.Noff n hn,mul_zero]
theorem scale_bin {C : Finset Four} {Q : Finset ℕ} {b : Strip23} (t : Track23 b)
    (G : Finset (ℤ × ℤ)) (h : Cover C Q) (R : ℕ) (N : Finset ℕ)
    (W : ℕ → ℝ) (a : ℝ) :
    t.actualBin G h R N (fun n => a*W n) = (a:ℂ) * t.actualBin G h R N W := by
  simp only [actualBin,cross_scale,mul_sum]
  apply sum_congr rfl
  intro k _
  split
  · simp only [mul_sum]
    exact sum_congr rfl (fun _ _ => mul_left_comm _ _ _)
  · rw [mul_zero]
theorem restore (H i d : ℕ) : ((M H i).n / ((Qs d).n:ℝ))^2 * amp48 H i d = 1 := by
  have hm := (M H i).pos
  have hq := (Qs d).pos
  unfold amp48
  field_simp
set_option maxRecDepth 18000 in
theorem normalized_bin48 (L : Foundations43) (A : Arithmetic47) (R : References42)
    (mother q₀ : Test) (D₀ : ℝ) (hD : 1 ≤ D₀) (f : Profile I) (a : Bands23) :
    ∀ᶠ H : ℕ in atTop, ∀ {Q : Finset ℕ} (i : ℕ) {W : ℕ} (hw : 0 < W)
    (k : Key) (hq' : ∀ q ∈ Q, 1 < q) (d : ℕ) (_hd : 4 ≤ (Qs d).n)
    {b : Strip23} (t : Track23 b) {G : Finset (ℤ × ℤ)} (_bin : t.Bin G)
    {S : Finset ℕ} (w : Windows (b:=b) S)
    (_shape : t.a = normalized H i b.X d t.a.u b.v b.r)
    (D : ℕ) (_hr : (radius H i d D:ℤ)<b.r ∨ b.r < -(radius H i d D:ℤ))
    (_hi : ∀ d ∈ b.D, b.sgn*(b.X*d:ℕ) = t.signIndex d)
    (n m : ℕ) (_hj : ∀ i ∉ sides S, 2*(2:ℝ)^n ≤ |(i:ℝ)|)
    (z q : ℝ) (_hq : 0 ≤ q)
    (_ds : ∀ j ∈ Finset.range (n+1), ∀ neg : Bool,
      Data H (t.chart a w j neg) a.band.dual mother q₀ D₀ z)
    (_sp : ∀ j ∈ Finset.range (n+1), ∀ neg : Bool,
      Samples H (t.chart a w j neg) f q),
    ‖t.actualBin G (cover H i hw b.X k hq' d) (radius H i d D) (N H i).span (N H i).val‖ ≤
      ((M H i).n / ((Qs d).n:ℝ))^2 * (t.remainder n m +
      (‖total (b:=b) (fun d k => t.coeff d k 0)‖ +
      ((n:ℝ)+1)*(24*q*(H:ℝ)^(z-1/125)))) := by
  filter_upwards [actual_bin48 L A R mother q₀ D₀ hD f a] with H estimate
  intro Q i W hw k hq' d hd b t G u S w shape D hr hi n m hj z q hq ds sp
  have sm : Sampling23 t.a (cover H i hw b.X k hq' d) (N H i).span (fun n => amp48 H i d * (N H i).val n) := by
    rw [shape]
    exact normalized_sampling _ _ _ _ _ _ hd _ _ _
  have hp : Smooth (cover H i hw b.X k hq' d) t.a.p := by
    rw [shape]
    exact smooth _
  have bound := estimate t u w sm hp hr hi n m hj z q hq ds sp
  rw [scale_bin,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg
    (show 0 ≤ amp48 H i d by unfold amp48; positivity)] at bound
  apply le_trans _ (mul_le_mul_of_nonneg_left bound
    (sq_nonneg ((M H i).n / ((Qs d).n:ℝ))))
  rw [← mul_assoc,restore,one_mul]
end MX48
