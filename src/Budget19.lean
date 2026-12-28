import Group19
open Finset
noncomputable section
namespace MX19
set_option autoImplicit false
set_option maxHeartbeats 2000000
open MX18
open scoped ContDiff

open MX
variable {C : Finset Four} {Q : Finset ℕ}

def bundle (A : Finset Rec) (k : ℤ × ℕ × ℕ) := A.filter fun x => x.key = k
def kind (i j : Rec) : ℕ := if i.j = j.j then 0 else if i.j.Coprime j.j then 1 else 2
def part (A : Finset Rec) (w : Rec → ℂ) (b : ℕ) :=
  ∑ k ∈ A.image Rec.key, ∑ i ∈ bundle A k, ∑ j ∈ bundle A k,
    if kind i j = b then (w i * star (w j)).re else 0

theorem split2 (A : Finset Rec) (w : Rec → ℂ) :
    (∑ k ∈ A.image Rec.key, ‖∑ i ∈ bundle A k, w i‖^2) =
      part A w 0 + part A w 1 + part A w 2 := by
  have he (z : ℂ) : ‖z‖^2 = (z * star z).re := by
    rw [Complex.star_def,Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]
  simp only [part,← sum_add_distrib]
  apply sum_congr rfl
  intro k _
  rw [he,star_sum,sum_mul]
  simp only [mul_sum,Complex.re_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  by_cases h : i.j = j.j
  · simp [kind,h]
  unfold kind
  by_cases hc : i.j.Coprime j.j
  · simp only [if_neg h,if_pos hc]; norm_num
  · simp only [if_neg h,if_neg hc]; norm_num

def price2 (A : Finset Rec) (w : Rec → ℂ) :=
  Real.sqrt (((A.image Rec.key).card:ℝ) * (part A w 0 + part A w 1 + part A w 2))

theorem second_square (A : Finset Rec) (w : Rec → ℂ) :
    ‖∑ i ∈ A, w i‖ ≤ price2 A w := by
  unfold price2
  rw [← sum_fiberwise_of_maps_to (s:=A) (t:=A.image Rec.key) (g:=Rec.key)
      (fun _ hx => mem_image_of_mem _ hx) w,← split2]
  refine (norm_sum_le _ _).trans (Real.le_sqrt_of_sq_le ?_)
  simpa only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,bundle] using
    sum_mul_sq_le_sq_mul_sq (A.image Rec.key) (fun _ => (1:ℝ)) (fun k => ‖∑ i ∈ bundle A k, w i‖)

def rawCharge (h : Cover C Q) (p : Test) (X R : ℕ) :=
  ‖zeroMode h p‖ + ‖corrections h p X‖ +
    (‖paired h p X (fun q i j => near q R i j)‖ + price2 (records h R) (weight h p X))

theorem charge_le (h : Cover C Q) (p : Test) (X R : ℕ) (hp : Smooth h p) :
    (modes h p X).re ≤ rawCharge h p X R := by
  apply (Complex.re_le_norm _).trans
  rw [primary h p X R hp,far_eq]
  exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _)
    ((norm_add_le _ _).trans (add_le_add le_rfl (second_square _ _))))

variable {H X W t : ℕ}
def fullPrice (l : Labels H) (hw : 0 < W) (X t : ℕ)
    (c : ∀ k, Cover ((l.grid hw).cell k) Q) (p : Key → Test) (R : Key → ℕ) :=
  ∑ k ∈ (l.grid hw).good (Labels.lower H) t,
    (Q.card:ℝ) * beta2 ((l.grid hw).cell k) * rawCharge (c k) (p k) X (R k) / 16

theorem prefix19 (l : Labels H) (hw : 0 < W)
    (ht : t ≤ H/2) (hx : t < X) (hq : ∀ q ∈ Q, 1 < q ∧ X.Coprime q)
    (c : ∀ k, Cover ((l.grid hw).cell k) Q) (p : Key → Test)
    (hp : ∀ k, Smooth (c k) (p k)) (R : Key → ℕ) :
    ∑ q ∈ Q, |prefixSum (modelError (R4 (l.actual hw)) X q) t| ≤
    Real.sqrt ((l.I.card:ℝ)*(2*W)^4 * fullPrice l hw X t c p R) +
      (l.grid hw).endpoint Q X t := by
  apply (front19 l hw ht hx hq c p hp).trans
  apply add_le_add_left
  apply Real.sqrt_le_sqrt
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply sum_le_sum
  intro k _
  have hb : 0 ≤ beta2 ((l.grid hw).cell k) := sum_nonneg fun _ _ => sq_nonneg _
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (charge_le _ _ X _ (hp k)) (by positivity)) (by norm_num)
end MX19
