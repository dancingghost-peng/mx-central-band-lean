import Harmonic54
open Finset Filter
noncomputable section
namespace MX54
open MX MX18 MX19 MX19.Estimate MX48 MX49 MX50 MX53
open scoped FourierTransform ContDiff Classical
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 12000
open Real

variable {g : ℝ → ℂ} {D x : ℝ} {z : ℂ} {n Q Y l j : ℕ}
theorem abel (hg : SmoothOne g D) (hz : ‖z‖ = 1) (hx : 0 ≤ x) (k : ℕ)
    (hk : k*x ≤ 5) :
    ‖(1-z)*(∑ t ∈ range (k+1), g (t*x)*z^t) + g (k*x)*z^(k+1)‖ ≤ D+D*(k*x) := by
  induction k with
  | zero =>
    simp only [zero_add, sum_range_one, Nat.cast_zero,zero_mul,pow_zero,mul_one,pow_one,mul_zero,add_zero]
    rw [show (1-z)*g 0+g 0*z=g 0 by ring]
    exact (hg.2 0 (by simp)).1
  | succ k ih =>
    have h : (k:ℝ)*x ≤ (↑(k+1:ℕ):ℝ)*x := by gcongr;omega
    specialize ih (h.trans hk)
    have hd := Convex.norm_image_sub_le_of_norm_deriv_le (f:=g)
      (fun t (_ht : t ∈ Set.Icc (0:ℝ) 5) => hg.1.differentiable (by simp) t)
      (fun t ht => (hg.2 t ht).2) (convex_Icc (0:ℝ) 5)
      ⟨by positivity,h.trans hk⟩ ⟨by positivity,hk⟩
    rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr h)] at hd
    rw [Finset.sum_range_succ _ (k+1)]
    let S := ∑ t ∈ range (k+1), g (t*x)*z^t
    let a := g ((k:ℝ)*x)
    let b := g (↑(k+1:ℕ)*x)
    rw [show (1-z)*(S+b*z^(k+1))+b*z^(k+1+1) =
      ((1-z)*S+a*z^(k+1))+(b-a)*z^(k+1) by ring]
    apply (norm_add_le _ _).trans
    rw [norm_mul (b-a),norm_pow,hz,one_pow,mul_one]
    exact (add_le_add ih hd).trans (by linarith)

def expo (n j q : ℕ) : ℂ := 𝐞 (-((j:ℝ)*q)/n)
def slice (Q l n j : ℕ) (g : ℝ → ℂ) (S : Finset ℕ) :=
  ∑ q ∈ S, if l ∣ q then g (q/(Q:ℝ))*expo n j q else 0
theorem prefix_bound (hg : SmoothOne g D) (hd : 0 ≤ D) (hq : 0 < Q)
    (hl : 0 < l) (hy : Y ≤ 5*Q) (n j : ℕ) :
    ‖(1-expo n j l)*slice Q l n j g (range (Y+1))‖ ≤ 7*D := by
  let x := (l:ℝ)/Q
  let z := expo n j l
  let k := Y/l
  have hz : ‖z‖ = 1 := Circle.norm_coe _
  have hh : (k:ℝ)*x ≤ 5 := by
    unfold x
    rw [←mul_div_assoc,div_le_iff₀ (by positivity)]
    exact_mod_cast (Nat.div_mul_le_self Y l).trans hy
  have he : slice Q l n j g (range (Y+1)) =
      ∑ t ∈ range (k+1), g (t*x)*z^t := by
    rw [slice,←sum_filter]
    symm
    apply sum_bij (fun t _ => t*l)
    · intro t ht
      exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le hl).mp
        (Nat.le_of_lt_succ (mem_range.mp ht)))),dvd_mul_left ..⟩
    · intro t _ u _ ht
      exact Nat.eq_of_mul_eq_mul_right hl ht
    · intro q h
      obtain ⟨hq',h'⟩ := mem_filter.mp h
      exact ⟨q/l,mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right
        (Nat.le_of_lt_succ (mem_range.mp hq')))),Nat.div_mul_cancel h'⟩
    intro t _
    unfold x z expo
    rw [Nat.cast_mul,mul_div_assoc,char_pow,show (t:ℝ)*(-((j:ℝ)*l)/n) = -(j*(t*(l:ℝ)))/n by ring]
  rw [he]
  have ha := abel hg hz (by unfold x;positivity) k hh
  have hb : ‖g (k*x)*z^(k+1)‖ ≤ D := by
    rw [norm_mul,norm_pow,hz,one_pow,mul_one]
    exact (hg.2 _ ⟨by unfold x; positivity,hh⟩).1
  have ht := norm_sub_le ((1-z)*(∑ t ∈ range (k+1), g (t*x)*z^t)+g (k*x)*z^(k+1))
    (g (k*x)*z^(k+1))
  rw [add_sub_cancel_right] at ht
  exact ht.trans ((add_le_add ha hb).trans (by nlinarith))

end MX54
