import Lane50
import Debit50
open Finset Filter
noncomputable section
namespace MX50
open MX MX18 MX19 MX19.Estimate MX48 MX49
open scoped FourierTransform ContDiff Classical
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 18000
open Real
variable {H i X d R U j v : ℕ} {r : ℤ} {e : ℤ × ℕ}


theorem all_modes (p : Test) {g v D : ℕ} (hg : 0 < g) (hv : 0 < v) (u n : ℤ)
    (hp : ∀ y : ℝ, ‖p.f y‖ ≤ 100)
    (hout : ∀ y : ℝ, p.f y ≠ 0 → 0 < y ∧ y ≤ 5*D) :
    ‖∑' l : ℤ, dual23 p g v u n l‖ ≤ 500*(D:ℝ) := by
  let S := Icc (1:ℤ) (5*D)
  let h (q : ℤ) := IsCoprime (q+(g:ℤ)*u) ((g*v:ℕ):ℤ)
  let z (q : ℤ) := if e : h q then (lift_choose (Nat.mul_pos hg hv) e).choose else 0
  let w (q : ℤ) := (𝐞 ((n:ℝ)*z q/((g*v:ℕ):ℝ)):ℂ)*p.f q
  have he : ∀ i : ℤ, i ∉ S → p.f i = 0 := by
    intro i hi
    by_contra hn
    obtain ⟨ha,hb⟩ := hout i hn
    have ht : (0:ℤ) < i := by exact_mod_cast ha
    exact hi (mem_Icc.mpr ⟨by omega,by exact_mod_cast hb⟩)
  have hw (q : ℤ) (_ : q ∈ S) (a : ℕ) (ha : a ∈ unitsK (g*v))
      (eq : ((g*v:ℕ):ℤ) ∣ (q+g*u)*a-1) :
      w q = (𝐞 ((n:ℝ)*a/((g*v:ℕ):ℝ)):ℂ)*p.f q := by
    have hc : h q := coprime_of_lift eq
    have hz := (lift_choose (Nat.mul_pos hg hv) hc).choose_spec
    have hi : z q = a := by unfold z; rw [dif_pos hc]; exact lift_unique hz.1 ha hz.2 eq
    unfold w
    rw [hi]
  rw [←poisson_units p S hg hv u n he w hw]
  apply (norm_sum_le _ _).trans
  apply le_trans (b:=∑ _q ∈ S, (100:ℝ))
  · apply sum_le_sum
    intro q _
    split
    · simpa only [w,norm_mul,Circle.norm_coe,one_mul] using hp q
    · simp
  have hc : S.card = 5*D := by rw [Int.card_Icc];omega
  rw [sum_const,nsmul_eq_mul,hc]
  push_cast
  linarith

theorem all_physical (hd : 4 ≤ (Qs d).n) {k : ℕ} (hk : 0 < k*j) (hv : 0 < v)
    (x : ℤ × ℤ) (u n : ℤ) :
    ‖∑' l : ℤ, dual23 (physical H i X d j v r x k) (k*j) v u n l‖ ≤ 500*(Qs d).n := by
  apply all_modes _ hk hv
  · intro y
    rw [physical,Profiles23.test]
    dsimp only
    rw [main_wave _ _ _ _ _ _ _ _ _ _ _ hd,norm_mul]
    exact (mul_le_mul (shape_le _ _) (wave_le ..) (norm_nonneg _) zero_le_one).trans (by norm_num)
  · intro y hy
    have ht := (main_support H i X d j v r x.1 x.2 _ y hy).1
    exact ⟨by linarith [Nat.cast_nonneg (α:=ℝ) (Qs d).n],ht.2⟩

end MX50
