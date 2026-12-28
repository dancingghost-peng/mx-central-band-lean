import Move53
open Finset Filter
noncomputable section
namespace MX53
open MX MX18 MX19 MX19.Estimate MX48 MX49
open scoped FourierTransform ContDiff Classical
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 18000
open Real MX50 MX52A

variable {X Y q y : ℕ} {A S : Finset ℕ}
theorem project_sum (G : Finset Two) (K : Finset ℕ) (w : ℕ → ℝ)
    (hw : ∀ n, 0 ≤ w n) (hk : ∀ x ∈ G, times x ∈ K) (hp : ∀ x ∈ G, 0 < times x) :
    ∑ x ∈ G, w (times x) ≤ ∑ n ∈ K, tau n * w n := by
  have hs : G.image times ⊆ K := image_subset_iff.mpr hk
  rw [←sum_fiberwise_of_maps_to (s:=G) (t:=G.image times) (g:=times)
    (fun x hx => mem_image_of_mem _ hx)]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg hs (fun n _ _ => mul_nonneg (tn n) (hw n)))
  apply sum_le_sum
  intro n hn
  have he := fiber G n hn hp
  apply le_trans (b:=∑ _x ∈ G.filter (fun x => times x = n), w n)
  · exact sum_le_sum fun x hx => (congrArg w (mem_filter.mp hx).2).le
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right he (hw n)

theorem rectangle (hX : X ≤ Y) (ha : ∀ a ∈ A, 0 < a)
    (hs : ∀ n ∈ S, 1 < n ∧ n.Coprime X)
    (hu : ∀ n ∈ S, ∀ a ∈ A, n*a ≤ Y) (Q : Finset ℕ) :
    ∑ n ∈ S, ∑ a ∈ A, ∑ q ∈ Q, (if n*a%q = X%q then (1:ℝ) else 0)
      ≤ 3*bowl Y := by
  rw [←sum_product']
  apply le_trans _ (le_trans (project_sum (S ×ˢ A) (Icc 1 Y) (fun n => tau (gap X n))
    (fun _ => tn _) ?_ ?_) (shifted X Y hX))
  · apply sum_le_sum
    intro x hx
    obtain ⟨hn,hm⟩ := mem_product.mp hx
    have he : times x ≠ X := by
      intro he
      have ht := (hs x.1 hn).2
      rw [←he] at ht
      have : x.1 = 1 := Nat.eq_one_of_dvd_coprimes ht dvd_rfl (dvd_mul_right _ _)
      exact (hs _ hn).1.ne' this
    have hp : gap X (times x) ≠ 0 := by unfold gap;omega
    rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one]
    apply Nat.cast_le.mpr
    apply card_le_card
    intro q hq
    refine Nat.mem_divisors.mpr ⟨?_,hp⟩
    have hc := Nat.modEq_iff_dvd.mp (show X ≡ times x [MOD q] from (mem_filter.mp hq).2.symm)
    unfold gap
    exact_mod_cast Int.natAbs_dvd_natAbs.mpr hc
  all_goals
    intro x hx
    obtain ⟨hn,hm⟩ := mem_product.mp hx
  · exact mem_Icc.mpr ⟨Nat.mul_pos (by have := (hs _ hn).1;omega) (ha _ hm),hu _ hn _ hm⟩
  exact Nat.mul_pos (by have := (hs _ hn).1;omega) (ha _ hm)
end MX53
