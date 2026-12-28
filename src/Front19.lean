import Progression19
open Finset
noncomputable section
namespace MX19
set_option autoImplicit false
set_option maxHeartbeats 2000000
open MX18
open scoped ContDiff

open MX
variable {H X W t : ℕ} {C : Finset Four} {Q : Finset ℕ}

def modes (h : Cover C Q) (p : Test) (X : ℕ) :=
  ∑ q ∈ h.qs, (h.ψ₀ q:ℂ) * ∑ y ∈ units q, (err C q y:ℂ)^2 *
    ∑' n : ℤ, freqTerm p q (root X q y) n

theorem poisson_first (h : Cover C Q) (p : Test) (hp : Smooth h p) (X : ℕ) :
    (dispersion h X:ℂ) = modes h p X := by
  unfold dispersion modes
  rw [Complex.ofReal_sum]
  apply sum_congr rfl
  intro q hq
  rw [Complex.ofReal_mul,Complex.ofReal_sum]
  congr 1
  apply sum_congr rfl
  intro y hy
  rw [Complex.ofReal_mul,Complex.ofReal_pow,line_sum h p hp X hq hy]

def boxesPrice (l : Labels H) (hw : 0 < W) (X t : ℕ)
    (c : ∀ k, Cover ((l.grid hw).cell k) Q) (p : Key → Test) :=
  ∑ k ∈ (l.grid hw).good (Labels.lower H) t,
    (Q.card:ℝ) * beta2 ((l.grid hw).cell k) * (modes (c k) (p k) X).re / 16

theorem priced (l : Labels H) (hw : 0 < W) (X t : ℕ)
    (c : ∀ k, Cover ((l.grid hw).cell k) Q) (p : Key → Test)
    (hp : ∀ k, Smooth (c k) (p k)) (hq : ∀ q ∈ Q, 1 < q ∧ X.Coprime q) :
    (∑ k ∈ (l.grid hw).good (Labels.lower H) t, ((l.grid hw).bill (c) X k)^2) =
      boxesPrice l hw X t c p := by
  apply sum_congr rfl
  intro k _
  have hd : 0 ≤ dispersion (c k) X :=
    (sum_nonneg (fun _ _ => sq_nonneg _)).trans (enlarge (c k) hq)
  have hb : 0 ≤ beta2 ((l.grid hw).cell k) := sum_nonneg fun _ _ => sq_nonneg _
  rw [Grid.bill,mul_pow,Real.sq_sqrt (by positivity),← poisson_first _ _ (hp k),Complex.ofReal_re]
  ring

theorem front19 (l : Labels H) (hw : 0 < W)
    (ht : t ≤ H/2) (hx : t < X) (hq : ∀ q ∈ Q, 1 < q ∧ X.Coprime q)
    (c : ∀ k, Cover ((l.grid hw).cell k) Q) (p : Key → Test)
    (hp : ∀ k, Smooth (c k) (p k)) :
    ∑ q ∈ Q, |prefixSum (modelError (R4 (l.actual hw)) X q) t| ≤
    Real.sqrt ((l.I.card:ℝ)*(2*W)^4 * boxesPrice l hw X t c p) +
      (l.grid hw).endpoint Q X t := by
  rw [← priced l hw X t c p hp hq]
  exact l.U3_grid hw ht hx hq c
end MX19
