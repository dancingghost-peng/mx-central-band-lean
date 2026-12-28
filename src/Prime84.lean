import Fibre84

open Finset Filter
noncomputable section
namespace MX84
open MX Real MX83
open MX19
open MX48 (Ax moduli bands band Qs low tile oriented Perm cut rough)
open MX77 (m0 breadth)
open MX55 (size)
open scoped FourierTransform ComplexConjugate Classical
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 20000
variable {H X M N m n p q r g t a b k s w v l u i j d W : ℕ}
variable {P Q S : Finset ℕ} {G A B U : ℝ}
variable {e : Ax} {y x : Four} {δ : Bool} {hw : 0<W} {κ : Key}

open MX54 (PrimeSW prim Ch)
theorem colsum84 (A : Finset Two) (n : ℕ) (χ : Ch d) :
    ∑ z ∈ A.filter (fun z => z.1=n), χ (times z) =
      χ n * ∑ p ∈ column A n, χ p := by
  rw [column,sum_image,mul_sum]
  · apply sum_congr rfl
    intro z hz
    rw [times,(mem_filter.mp hz).2,Nat.cast_mul,map_mul]
  intro x hx y hy he
  exact Prod.ext ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm) he

theorem colbound (hy : Setup H t B e y) (sw : PrimeSW H) (a : MX53.Room H)
    (hE : 0 < X*v) (he : X*v ≤ 50*H^2) (hz : 2*jBase e ≤ 25*H)
    (hd : 2 ≤ d) (hu : (d:ℝ) ≤ (logScale H)^400)
    {χ : Ch d} (hχ : χ ∈ prim d) (n : ℕ) :
    ‖∑ z ∈ (kept (cell H X e δ l hw κ) v).filter (fun z => z.1=n), χ (times z)‖ ≤
      (2*(jBase e:ℝ))/(logScale H)^404 := by
  let S := column (kept (cell H X e δ l hw κ) v) n
  have hL := a.pos
  rw [colsum84,norm_mul]
  apply (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)).trans
  change ‖∑ p ∈ S, χ p‖ ≤ _
  by_cases hs : S.Nonempty
  · let r := S.min' hs
    let u := S.max' hs
    have hl : r ∈ S := min'_mem _ hs
    have hr : u ∈ S := max'_mem _ hs
    have hub : u ≤ 2*jBase e := (facts hy hr).2.2.2.1.le
    have hEq : S = (Icc r u).filter fun p => p.Prime ∧ p.Coprime (X*v) := by
      ext p
      rw [mem_filter,mem_Icc]
      exact ⟨fun h => ⟨⟨min'_le _ _ h,le_max' _ _ h⟩,(facts hy h).1,(facts hy h).2.2.1⟩,
        fun h => convex84 hy hl hr h.1.1 h.1.2 h.2.1 h.2.2⟩
    rw [hEq]
    apply (sw d hd hu χ hχ _ hE he r u (facts hy hl).2.1 (min'_le _ _ hr) (hub.trans hz)).trans
    exact div_le_div_of_nonneg_right (by exact_mod_cast hub) (by positivity)
  rw [not_nonempty_iff_eq_empty.mp hs,sum_empty,norm_zero]
  positivity

end MX84

