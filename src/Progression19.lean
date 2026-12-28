import Poisson19
import Labels19
open Finset
noncomputable section
namespace MX19
set_option autoImplicit false
set_option maxHeartbeats 2000000
open MX18
open scoped ContDiff

open MX Real
variable {X q y x : ℕ} {C : Finset Four} {Q : Finset ℕ}

def root (X q y : ℕ) := if h : 1 < q ∧ y.Coprime q then X * Classical.choose (Nat.exists_mul_mod_eq_one_of_coprime h.2 h.1) else 0

def Smooth (h : Cover C Q) (p : Test) :=
  (∀ q ∈ h.qs, 1 < q) ∧
  (∀ n : ℕ, p.f n = h.ψ n) ∧
  (∀ n : ℕ, n ∉ h.ms → h.ψ n = 0) ∧
  (∀ n : ℤ, n < 0 → p.f n = 0)

theorem root_eq (hq : 1 < q) (hy : y.Coprime q) :
    y*root X q y % q = X%q := by
  have hh : 1 < q ∧ y.Coprime q := ⟨hq,hy⟩
  have hz := (Classical.choose_spec (Nat.exists_mul_mod_eq_one_of_coprime hh.2 hh.1)).2
  rw [root,dif_pos hh,mul_left_comm,← Nat.mul_mod_mod,hz,mul_one]

theorem on_progression (hq : 1 < q) (hy : y.Coprime q) (m : ℕ) :
    y*m%q = X%q ↔ (q:ℤ) ∣ (m:ℤ) - root X q y := by
  rw [← Nat.modEq_iff_dvd]
  exact ⟨fun he => Nat.ModEq.cancel_left_of_coprime hy.symm ((root_eq hq hy).trans he.symm),
    fun he => (Nat.ModEq.mul_left y he.symm).trans (root_eq hq hy)⟩

theorem line_sum (h : Cover C Q) (p : Test) (hp : Smooth h p)
    (X : ℕ) (hq : q ∈ h.qs) (hy : y ∈ units q) :
    ((∑ m ∈ h.ms, if y*m % q = X%q then h.ψ m else 0:ℝ):ℂ) =
      ∑' k : ℤ, freqTerm p q (root X q y) k := by
  have hq' := hp.1 q hq
  have hc : 0 < q := by omega
  have hu := (mem_filter.mp hy).2
  let x := root X q y
  let D := h.ms.filter (fun m => y*m%q = X%q)
  let f := fun m : ℕ => ((m:ℤ) - x) / q
  let g := fun k : ℤ => (x:ℤ)+q*k
  have hg (m : ℕ) (hm : m ∈ D) : g (f m) = m := by
    have he := (on_progression hq' hu m).mp (mem_filter.mp hm).2
    unfold g f x
    rw [Int.mul_ediv_cancel' he]; ring
  have hi : Function.Injective g := by
    intro i j he
    exact mul_left_cancel₀ (show (q:ℤ) ≠ 0 by omega) (add_left_cancel he)
  have ht (k : ℤ) : p.f ((root X q y:ℝ) + q*k) = p.f (g k) := by
    simp [g,x]
  rw [← (progression p (show (0:ℝ)<q by positivity) (root X q y)).2,← sum_filter]
  simp_rw [ht]
  rw [tsum_eq_sum (s:=D.image f)]
  · rw [sum_image,Complex.ofReal_sum]
    · apply sum_congr rfl
      intro m hm
      rw [hg m hm,Int.cast_natCast,hp.2.1]
    · intro m hm n hn he
      exact Int.ofNat_inj.mp ((hg m hm).symm.trans ((congrArg g he).trans (hg n hn)))
  · intro k hk
    by_cases hn : g k < 0
    · exact hp.2.2.2 _ hn
    have hv := Int.toNat_of_nonneg (le_of_not_gt hn)
    have ha : (g k).toNat ∉ h.ms := by
      intro he
      have hh : (g k).toNat ∈ D := mem_filter.mpr ⟨he,(on_progression hq' hu _).mpr
        ⟨k,by rw [hv]; unfold g x; ring⟩⟩
      exact hk (mem_image.mpr ⟨_,hh,hi ((hg _ hh).trans hv)⟩)
    rw [← hv,Int.cast_natCast,hp.2.1,hp.2.2.1 _ ha,Complex.ofReal_zero]
end MX19
