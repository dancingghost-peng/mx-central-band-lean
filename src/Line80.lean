import Core80
import Poisson19
open Finset Filter
noncomputable section
namespace MX80
open MX Real MX79
open ArithmeticFunction
open MX53 (tau tn)
open MX76 (U Env slack76 environs)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
variable {H X M N m n p q r g t a b l u i j d : ℕ}
variable {P Q S : Finset ℕ} {G A B : ℝ} {c f : ℕ → ℝ}

open MX19 (freqTerm progression)
def line (H M l z : ℕ) :=
  ∑ m ∈ Icc 1 (pad M), if z ≡ m [MOD l] then curve H M m else (0:ℝ)

theorem line_poisson (H : ℕ) (hm : 0<M) (hl : 0<l) (z : ℕ) :
    (line H M l z : ℂ) = ∑' k : ℤ, freqTerm (MX79.test H M hm) l z k := by
  let p := MX79.test H M hm
  let E := (Icc 1 (pad M)).filter (fun m => z ≡ m [MOD l])
  let f := fun m : ℕ => ((m:ℤ) - z) / l
  let g := fun k : ℤ => (z:ℤ)+l*k
  have hg (m : ℕ) (h : m ∈ E) : g (f m) = m := by
    have he := Nat.modEq_iff_dvd.mp (mem_filter.mp h).2
    unfold g f
    rw [Int.mul_ediv_cancel' he]; ring
  have hi : Function.Injective g := by
    intro i j he
    exact mul_left_cancel₀ (show (l:ℤ) ≠ 0 by omega) (add_left_cancel he)
  have ht (k : ℤ) : p.f ((z:ℝ)+l*k) = p.f (g k) := by simp [g]
  rw [← (progression p (show (0:ℝ)<l by positivity) z).2,line,←sum_filter]
  simp_rw [ht]
  rw [tsum_eq_sum (s:=E.image f)]
  · rw [sum_image,Complex.ofReal_sum]
    · apply sum_congr rfl
      intro m h
      rw [hg m h,Int.cast_natCast]
      rfl
    · intro m h n hn he
      exact Int.ofNat_inj.mp ((hg m h).symm.trans ((congrArg g he).trans (hg n hn)))
  intro k hk
  have out : g k < 1 ∨ (pad M:ℤ) < g k := by
    by_contra! h
    have hv : ((g k).toNat:ℤ) = g k := Int.toNat_of_nonneg (by omega)
    have ha : (g k).toNat ∈ E := by
      refine mem_filter.mpr ⟨mem_Icc.mpr (by omega),Nat.modEq_iff_dvd.mpr ⟨k,?_⟩⟩
      rw [hv];unfold g;ring
    exact hk (mem_image.mpr ⟨_,ha,hi ((hg _ ha).trans hv)⟩)
  exact (congrArg Complex.ofReal (crop H hm (g k) out)).trans Complex.ofReal_zero

theorem line_one (H M : ℕ) : line H M 1 0 = MX79.samples H M := by
  simp [line,MX79.samples,Nat.ModEq,Nat.mod_one]

end MX80

