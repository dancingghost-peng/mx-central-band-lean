import Apply60
import Both60
open Finset Filter
noncomputable section
namespace MX60
open MX59 MX49
open MX MX18 MX19 MX19.Estimate MX19.Estimate.Spec MX58
open scoped FourierTransform ContDiff Classical SchwartzMap
open Real MeasureTheory FourierTransform
set_option autoImplicit false
set_option maxHeartbeats 5400000
set_option maxRecDepth 18000
open MX48

theorem singleton_aux {H i d R X : ℕ} {C : Finset ℕ} {c : ℕ}
    (a : Auxiliary H i d R X C) (hc : c ∈ C) : Auxiliary H i d R X {c} := by
  have g : ∀ t ∈ ({c} : Finset ℕ), t ∈ C := by simpa using hc
  exact ⟨fun _ h => a.prime _ (g _ h),
    fun _ h _ h' => a.same _ (g _ h) _ (g _ h'),
    fun _ h => a.span _ (g _ h),fun _ h => a.step _ (g _ h)⟩

theorem reduce_price {H : ℕ} {C₀ D S : ℝ} (u : Slow H)
    (hc : 0 ≤ C₀) (hd : 0 ≤ D) (hs : 0 ≤ S) {C : Finset ℕ}
    (he : (C.card:ℝ) ≤ speed H) :
    (2+C.card:ℝ)*(C₀*(H:ℝ)^(-save)*S+D/(H:ℝ)^32) ≤
      2*C₀*(H:ℝ)^(-(1/5000:ℝ))*S+2*D/(H:ℝ)^31 := by
  have hp : (1:ℝ) ≤ H := by exact_mod_cast u.pos
  have hh : 0 < (H:ℝ) := by linarith
  have he' : (2+C.card:ℝ) ≤ 2*speed H := by linarith [u.tiny]
  have hi := u.tiny_le (by decide : 1 ≤ 100)
  rw [pow_one] at hi
  have ht : speed H*(H:ℝ)^(-save) ≤ (H:ℝ)^(-(1/5000:ℝ)) := by
    unfold speed
    rw [←Real.rpow_add hh]
    exact rpow_le_rpow_of_exponent_le hp (by unfold save;norm_num)
  rw [mul_add]
  apply add_le_add
  · calc
      _ ≤ 2*speed H*(C₀*(H:ℝ)^(-save)*S) := by gcongr
      _ = 2*C₀*(speed H*(H:ℝ)^(-save))*S := by ring
      _ ≤ _ := by gcongr
  · calc
      _ ≤ 2*H*(D/(H:ℝ)^32) := by gcongr;linarith
      _ = _ := by field_simp

theorem full60 :
    ∃ C₀ D : ℝ, 0 ≤ C₀ ∧ 0 ≤ D ∧ ∀ᶠ H : ℕ in atTop,
      ∀ {i d X W L : ℕ} (f : MX57.Frame H i d) (hw : 0 < W) (κ : Key)
        (hx : H ≤ X) (_ : X < 2*H) (_ : MX57.Good H i) (_ : 0 < L)
        (hl : 2*(L:ℝ) ≤ speed H),
      let s := rowSeven f hw κ hx (reach H i d L) (bandPrimes X L) (actual_primes f hl X)
      s.Original H →
      ‖s.complete‖ ≤ C₀*(H:ℝ)^(-(1/5000:ℝ))*reference (nomQ H)
        (nomK H (rowF f) (rowZ H i)) (J H i) + D/(H:ℝ)^31 := by
  obtain ⟨C₀,D,hc,hd,h⟩ := row60
  refine ⟨2*C₀,2*D,by positivity,by positivity,?_⟩
  filter_upwards [h,slow] with H h h'
  intro i d X W L f hw κ hx hu hg hp hl s o
  have a := actual_aux f h' hl X
  have he : (s.C.card:ℝ) ≤ speed H := by
    have ha : s.C ⊆ Icc 1 (2*L) := fun c hc => mem_Icc.mpr
      ⟨(a.prime c hc).1.pos,(mem_Icc.mp (mem_filter.mp hc).1).2⟩
    exact (Nat.cast_le.mpr (card_le_card ha)).trans (by simpa using hl)
  rw [←row_j f]
  apply le_trans _ (reduce_price h' hc hd (by unfold reference nomQ nomK;positivity) he)
  refine s.combine ?_ ?_
  · rw [←s.square_eq]
    exact h f hw κ hx hu a hg (reach_le f hp) (band_size hl) o
  intro c hmem
  rw [←(s.single hmem).square_eq]
  exact h f hw κ hx hu (singleton_aux a hmem) hg (reach_le f hp)
    (by intro t ht;rw [mem_singleton.mp ht];exact band_size hl c hmem) (s.single_raw hmem o)

end MX60
