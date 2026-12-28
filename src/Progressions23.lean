import Residue23
open Finset
open MeasureTheory Real FourierTransform
open scoped FourierTransform ContDiff
noncomputable section
namespace MX19
set_option autoImplicit false
set_option maxHeartbeats 2200000
open MX18

variable {c z : ℕ}

theorem shifted_line (p : Test) (S : Finset ℤ) (t : ℤ)
    (out : ∀ i : ℤ, i ∉ S → p.f i = 0)
    (hc : 0 < c) (hz : z ∈ unitsK c) :
    (∑' i : ℤ, p.f (invK c z - t + c*i)) =
    ∑ q ∈ S, if (c:ℤ) ∣ (q+t)*z-1 then p.f q else 0 := by
  let B := S.filter (fun q => (c:ℤ) ∣ (q+t)*z-1)
  let f := fun q : ℤ => (q+t-Nat.gcdA z c)/c
  let g := fun i : ℤ => Nat.gcdA z c-t+c*i
  have ih : Function.Injective g := by
    intro i j he
    exact mul_left_cancel₀ (show (c:ℤ) ≠ 0 by omega) (add_left_cancel he)
  have he (q : ℤ) (hq : q ∈ B) : g (f q) = q := by
    have hd := (lift_iff hz).mp (mem_filter.mp hq).2
    unfold g f
    rw [Int.mul_ediv_cancel' hd]; ring
  have hm (i : ℤ) : p.f (invK c z - t + c*i) = p.f (g i) := by simp [g,invK]
  simp_rw [hm]
  rw [← sum_filter,tsum_eq_sum (s:=B.image f)]
  · rw [sum_image]
    · exact sum_congr rfl fun q hq => by rw [he q hq]
    · intro i hi j hj e
      exact (he i hi).symm.trans ((congrArg g e).trans (he j hj))
  · intro i hi
    apply out
    intro h
    have hu : g i ∈ B := mem_filter.mpr ⟨h,(lift_iff hz).mpr ⟨i,by unfold g; ring⟩⟩
    exact hi (mem_image.mpr ⟨_,hu,ih (he _ hu)⟩)

def dual23 (p : Test) (g v : ℕ) (u n h : ℤ) :=
  ((((g*v:ℕ):ℂ)⁻¹ * 𝓕 p.f (h/((g*v:ℕ):ℝ))) *
    ((𝐞 (-(h:ℝ)*u/v):ℂ) * signedKl n h (g*v)))

/-- The summand F is specified only on the original unit fibre.
No cancellation estimate and no representation count is supplied. -/
theorem poisson_units (p : Test) (S : Finset ℤ) {g v : ℕ}
    (hg : 0 < g) (hv : 0 < v) (u n : ℤ)
    (out : ∀ i : ℤ, i ∉ S → p.f i = 0)
    (F : ℤ → ℂ) (H : ∀ q ∈ S, ∀ z ∈ unitsK (g*v),
      ((g*v:ℕ):ℤ) ∣ (q+g*u)*z-1 →
      F q = (𝐞 ((n:ℝ)*z/((g*v:ℕ):ℝ)):ℂ)*p.f q) :
    (∑ q ∈ S, if IsCoprime (q+g*u) ((g*v:ℕ):ℤ) then F q else 0) =
      ∑' h : ℤ, dual23 p g v u n h := by
  unfold dual23
  rw [← second_poisson p hg hv u n]
  have he (z : ℕ) (hz : z ∈ unitsK (g*v)) :=
    shifted_line p S ((g:ℤ)*u) out (Nat.mul_pos hg hv) hz
  simp only [Int.cast_mul,Int.cast_natCast] at he
  rw [sum_congr rfl (g:=fun z : ℕ => (𝐞 ((n:ℝ)*z/((g*v:ℕ):ℝ)):ℂ) *
    ∑ q ∈ S, if ((g*v:ℕ):ℤ) ∣ (q+g*u)*z-1 then p.f q else 0)
      (fun z hz => by rw [he z hz])]
  simp only [mul_sum]
  rw [sum_comm (s:=unitsK (g*v))]
  apply sum_congr rfl
  intro q hq
  split
  · rename_i h
    obtain ⟨z,hz,he⟩ := lift_choose (Nat.mul_pos hg hv) h
    rw [sum_eq_single_of_mem z hz,if_pos he,H q hq z hz he]
    intro w hw hn
    rw [if_neg (fun h' => hn (lift_unique hw hz h' he)),mul_zero]
  · rename_i h
    symm
    exact sum_eq_zero fun z _ => by rw [if_neg (fun he => h (coprime_of_lift he)),mul_zero]
end MX19
