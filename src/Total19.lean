import Outer19
open Finset
noncomputable section
namespace MX19
set_option autoImplicit false
set_option maxHeartbeats 2000000
open MX18
open scoped ContDiff

open MX
variable {C : Finset Four} {Q : Finset ℕ} {H W X R t : ℕ}

structure Window (h : Cover C Q) (R : ℕ) where
  T : Finset Node
  W : Node → ℝ
  B : ℝ
  incl : (records h R).image Rec.key ⊆ T
  pos : ∀ t ∈ T, 0 ≤ W t
  major : ∀ t ∈ (records h R).image Rec.key, 1 ≤ W t
  mult : ∀ n, ((reps C n).card:ℝ) ≤ B

variable {h : Cover C Q}
def chargeWindow (p : Test) (X : ℕ) (a : Window h R) :=
  ‖zeroMode h p‖ + ‖corrections h p X‖ +
  (‖paired h p X (fun q i j => near q R i j)‖ +
    Real.sqrt ((((records h R).image Rec.key).card:ℝ) *
      (a.B^2 * enlarged h p X R a.T a.W)))

theorem window_le (p : Test) (X : ℕ) (a : Window h R) (hc : Independent C) :
    rawCharge h p X R ≤ chargeWindow p X a :=
  add_le_add le_rfl (add_le_add le_rfl
    (outer_positive h p X R hc a.T a.W a.incl a.pos a.major a.B a.mult))

structure Plan (l : Labels H) (hw : 0 < W) (X : ℕ) (Q : Finset ℕ) where
  c : ∀ k, Cover (((l.grid hw).prune X).cell k) Q
  p : Key → Test
  hp : ∀ k, Smooth (c k) (p k)
  R : Key → ℕ
  a : ∀ k, Window (c k) (R k)

variable {l : Labels H} {hw : 0 < W}
def Plan.amount (z : Plan l hw X Q) (t : ℕ) :=
  let g := (l.grid hw).prune X
  let inner := ∑ k ∈ g.good (Labels.lower H) t,
    (Q.card:ℝ)*beta2 (g.cell k)*chargeWindow (z.p k) X (z.a k)/16
  Real.sqrt ((l.I.card:ℝ)*(2*W)^4 * inner) + g.endpoint Q X t +
    boundaryCharge ((l.grid hw).removed X (Labels.lower H) t) Q X

theorem Plan.bound (z : Plan l hw X Q)
    (ht : t ≤ H/2) (hx : t < X) (hq : ∀ q ∈ Q, 1 < q ∧ X.Coprime q) :
    ∑ q ∈ Q, |prefixSum (modelError (R4 (l.actual hw)) X q) t| ≤ z.amount t := by
  apply (pruned_prefix l hw ht hx hq z.c z.p z.hp z.R).trans
  unfold Plan.amount Grid.amount
  dsimp only
  apply add_le_add_left
  apply add_le_add_left
  apply Real.sqrt_le_sqrt
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply sum_le_sum
  intro k _
  have hb : 0 ≤ beta2 (((l.grid hw).prune X).cell k) := sum_nonneg fun _ _ => sq_nonneg _
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (window_le _ _ (z.a k) (grid_independent l hw X k)) (by positivity)) (by norm_num)

/-- A common prefix and a common support for all modulus bands. -/
theorem global19 (I : Finset ℕ) (band : ℕ → Finset ℕ)
    (dis : (I : Set ℕ).PairwiseDisjoint band) (cover : I.biUnion band = Q)
    (z : ∀ i, Plan l hw X (band i))
    (ht : t ≤ H/2) (hx : t < X) (hq : ∀ q ∈ Q, 1 < q ∧ X.Coprime q) :
    ∑ q ∈ Q, |prefixSum (modelError (R4 (l.actual hw)) X q) t| ≤
      ∑ i ∈ I, (z i).amount t := by
  rw [← cover,sum_biUnion dis]
  apply sum_le_sum
  intro i hi
  apply (z i).bound ht hx
  intro q hq'
  exact hq _ (cover ▸ mem_biUnion.mpr ⟨i,hi,hq'⟩)
end MX19
