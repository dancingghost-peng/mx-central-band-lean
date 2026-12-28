import Projected58
import Separate23
open Finset Filter
noncomputable section
namespace MX59
open MX MX18 MX19 MX19.Estimate MX19.Estimate.Spec MX58
open scoped FourierTransform ContDiff Classical SchwartzMap
open Real MeasureTheory FourierTransform
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 18000

open MX49
abbrev Pair := ℕ × ℕ
abbrev Chart := Pair → 𝓢(Plane,ℂ)
variable {N B W P A a b j U z : ℕ} {D S C : Finset ℕ} {E : Finset Pair}
variable {sg : ℤ} {Z F L η δ J : ℝ}

def label (a b j U : ℕ) (x : Pair) := (det a b j U x).toNat
def entry (W B A : ℕ) (sg : ℤ) (u : ℕ → ℂ) (φ : Test) (d l c : ℕ) :=
  if 0 < c ∧ W ∣ c then star (u l) *
    ((if c.Coprime B then kreis B c sg (A*d) l else 0) / c) * φ.f (log c) else 0

def integralBox (W B A a b j U : ℕ) (sg : ℤ) (E : Finset Pair) (S C : Finset ℕ)
    (u : ℕ → ℂ) (φ : Test) (G : Pair → ℕ → ℕ → ℂ) :=
  ∑ x ∈ E, ∑ l ∈ S, ∑ c ∈ C, entry W B A sg u φ (label a b j U x) l c * G x l c

def term (G : Chart) (w : Plane) (x : Pair) (l c : ℕ) :=
  𝓕 (G x) w * osc23 (w 0) (log c) * osc23 (w 1) (log l)
def evalAt (G : Chart) (x : Pair) (l c : ℕ) := G x (pt (log c) (log l))
def coef (G : Chart) (J : ℝ) (w : Plane) (x : Pair) := 𝓕 (G x) w / (MX19.allowance J 208 w:ℂ)

theorem term_int (G : Chart) (x : Pair) (l c : ℕ) :
    Integrable (fun w => term G w x l c) := plane_int (G x) _ _

theorem separate (p : Plane58 a b j U z E D) (G : Chart)
    (u : ℕ → ℂ) (φ : Test) (hJ : 0 < J)
    (out : ∀ c ∉ C, 0 < c → W ∣ c → φ.f (log c) = 0) :
    integralBox W B A a b j U sg E S C u φ (evalAt G) =
    ∫ w : Plane, (MX19.allowance J 208 w:ℂ) *
      auxSum W B A sg D S (project a b j U E (coef G J w))
        (rightTwist u (w 1)) (modulate φ (w 0)) := by
  let T := fun x l c => entry W B A sg u φ (label a b j U x) l c
  have hi (x : Pair) (l c : ℕ) := (term_int G x l c).const_mul (T x l c)
  apply Eq.trans (b:=∫ w : Plane, integralBox W B A a b j U sg E S C u φ (term G w))
  · unfold integralBox
    rw [integral_finsetSum _ (fun x _ => integrable_finsetSum _ (fun l _ =>
      integrable_finsetSum _ (fun c _ => hi x l c)))]
    apply sum_congr rfl
    intro x _
    rw [integral_finsetSum _ (fun l _ => integrable_finsetSum _ (fun c _ => hi x l c))]
    apply sum_congr rfl
    intro l _
    rw [integral_finsetSum _ (fun c _ => hi x l c)]
    apply sum_congr rfl
    intro c _
    rw [evalAt,plane_inv,integral_const_mul]
    rfl
  apply integral_congr_ae
  filter_upwards with w
  have hz : (MX19.allowance J 208 w:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (by unfold MX19.allowance;positivity)
  unfold integralBox auxSum contract
  rw [← sum_fiberwise_of_maps_to (s:=E) (t:=D) (g:=label a b j U) p.inside,mul_sum]
  apply sum_congr rfl
  intro d _
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro l _
  rw [modWeight,tsum_eq_sum (s:=C)]
  · simp only [project,fibre,sum_mul,mul_sum]
    rw [sum_comm (s:=C)]
    apply sum_congr rfl
    intro x hx
    have e : label a b j U x = d := (mem_filter.mp hx).2
    rw [e]
    apply sum_congr rfl
    intro c _
    simp only [entry,term,coef,rightTwist,star_mul,star_star,modulate]
    split
    · field_simp
    · simp
  · intro c hc
    split
    · rename_i h
      simp [modulate,out _ hc h.1 h.2]
    · rfl

end MX59
