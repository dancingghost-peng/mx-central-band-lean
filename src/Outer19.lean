import Project19
open Finset
noncomputable section
namespace MX19
set_option autoImplicit false
set_option maxHeartbeats 2000000
open MX18
open scoped ContDiff

open MX
variable {C : Finset Four} {Q : Finset ℕ} {H W X R : ℕ}

def wave (h : Cover C Q) (p : Test) (X : ℕ) (t : Node) (u : Two) :=
  (h.ψ₀ u.2:ℂ)*high X u.2 (t.2.1%u.2) p
def innerLine (h : Cover C Q) (p : Test) (X R : ℕ) (t : Node) :=
  ∑ u ∈ choices (shortAxis C) h.qs R t, wave h p X t u

theorem factor (h : Cover C Q) (p : Test) (X R : ℕ) (t : Node)
    (hc : Independent C) (hk : t.2.2 ∈ longAxis C) :
    ∑ x ∈ bundle (records h R) t, weight h p X x =
      ((reps C t.2.1).card:ℂ) * innerLine h p X R t := by
  calc
    _ = ∑ u ∈ support2 h R t, wave h p X t u.2 := by
      apply sum_bij (fun x _ => proj x)
      · exact fun _ hx => (maps_project hx).1
      · intro x hx y hy he
        exact (maps_project hx).2.symm.trans
          ((congrArg (makeRec t) he).trans (maps_project hy).2)
      · exact fun u hu => ⟨makeRec t u,maps_back hc hk hu,rfl⟩
      · intro x hx
        exact (congrArg (weight h p X) (maps_project hx).2).symm
    _ = _ := by simp only [support2,sum_product,sum_const,nsmul_eq_mul,innerLine]

def enlarged (h : Cover C Q) (p : Test) (X R : ℕ) (T : Finset Node) (W : Node → ℝ) :=
  ∑ t ∈ T, W t * ‖innerLine h p X R t‖^2

theorem outer_positive (h : Cover C Q) (p : Test) (X R : ℕ)
    (hc : Independent C) (T : Finset Node) (W : Node → ℝ)
    (ht : (records h R).image Rec.key ⊆ T)
    (hw : ∀ t ∈ T, 0 ≤ W t) (hW : ∀ t ∈ (records h R).image Rec.key, 1 ≤ W t)
    (B : ℝ) (hb : ∀ n, ((reps C n).card:ℝ) ≤ B) :
    price2 (records h R) (weight h p X) ≤
      Real.sqrt ((((records h R).image Rec.key).card:ℝ) * (B^2 * enlarged h p X R T W)) := by
  rw [price2,← split2]
  apply Real.sqrt_le_sqrt
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold enlarged
  rw [mul_sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg ht (fun t ht _ =>
    mul_nonneg (sq_nonneg B) (mul_nonneg (hw t ht) (sq_nonneg _))))
  apply sum_le_sum
  intro t he
  have hk : t.2.2 ∈ longAxis C := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp he
    exact (constraints hx).2.2.2
  rw [factor h p X R t hc hk,norm_mul,Complex.norm_natCast,mul_pow]
  exact mul_le_mul (pow_le_pow_left₀ (by positivity) (hb _) 2)
    (le_mul_of_one_le_left (sq_nonneg _) (hW t he)) (sq_nonneg _) (sq_nonneg _)
end MX19
