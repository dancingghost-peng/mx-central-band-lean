import Steps81
open Finset Filter
noncomputable section
namespace MX81
open MX Real MX79
open MX80
open scoped FourierTransform ComplexConjugate
open MX53 (tau tn)
open MX76 (Env slack76 environs)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
variable {H X M N m n p q r g t a b k s w v l u i j d : ℕ}
variable {P Q S : Finset ℕ} {G A B U : ℝ} {c f : ℕ → ℝ}

variable {ι : Type} {I : Finset ι}

theorem trace_grid (F : ι → ℝ → ℂ) (T : ι → ℝ) (hu : 0≤U) (hb : 0≤B)
    (hp : ∀ i ∈ I, 0 ≤ T i ∧ T i ≤ B) (hz : ∀ i ∈ I, F i 0 = 0)
    (hd : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ B →
      (∑ i ∈ I, ‖F i b - F i a‖^2) ≤ U*(b-a)^2) :
    (∑ i ∈ I, ‖F i (T i)‖^2) ≤ U*B^2 := by
  let P := insert B (insert (0:ℝ) (I.image T))
  have hz' : (0:ℝ) ∈ P := mem_insert_of_mem (mem_insert_self ..)
  have ht (i) (hi : i ∈ I) : T i ∈ P :=
    mem_insert_of_mem (mem_insert_of_mem (mem_image_of_mem T hi))
  have hr (x : ℝ) (hx : x ∈ P) : 0≤x ∧ x≤B := by
    simp only [P,mem_insert,mem_image] at hx
    rcases hx with rfl|rfl|⟨i,hi,rfl⟩
    · exact ⟨hb,le_rfl⟩
    · exact ⟨le_rfl,hb⟩
    exact hp i hi
  let F' (x : ℝ) (i : ι) := F i (min (T i) x)
  let E (x : ℝ) := ∑ i ∈ I, ‖F' x i‖^2
  have e0 : E 0 = 0 := by
    apply sum_eq_zero
    intro i hi
    simp [F',min_eq_right (hp i hi).1,hz i hi]
  have eB : (∑ i ∈ I, ‖F i (T i)‖^2) = E B := by
    exact sum_congr rfl fun i hi => by simp [F',min_eq_left (hp i hi).2]
  rw [eB]
  by_contra! he
  let bad := P.filter (fun x => U*x^2 < E x)
  have hbad : bad.Nonempty := ⟨B,mem_filter.mpr ⟨mem_insert_self ..,he⟩⟩
  let b := bad.min' hbad
  obtain ⟨hbp,hb'⟩ := mem_filter.mp (show b ∈ bad from min'_mem ..)
  have hb0 : 0<b := lt_of_le_of_ne (hr b hbp).1 (by
    intro h
    rw [←h,e0] at hb'
    exact hb'.not_ge (by positivity))
  let R := P.filter (fun x => x < b)
  have hR : R.Nonempty := ⟨0,mem_filter.mpr ⟨hz',hb0⟩⟩
  let a := R.max' hR
  obtain ⟨hap,hab⟩ := mem_filter.mp (show a ∈ R from max'_mem ..)
  have ha := (hr a hap).1
  have he' : E a ≤ U*a^2 := by
    by_contra! hh
    exact hab.not_ge (min'_le bad a (mem_filter.mpr ⟨hap,hh⟩))
  have hi : (∑ i ∈ I, ‖F' b i - F' a i‖^2) ≤ U*(b-a)^2 := by
    apply le_trans _ (hd a b ha hab (hr b hbp).2)
    apply sum_le_sum
    intro i h
    by_cases ht' : T i < b
    · have hta : T i ≤ a := le_max' R _ (mem_filter.mpr ⟨ht i h,ht'⟩)
      simp only [F',min_eq_left hta,min_eq_left ht'.le,sub_self,norm_zero]
      exact pow_le_pow_left₀ (by norm_num) (norm_nonneg _) _
    have hbt := le_of_not_gt ht'
    simp only [F',min_eq_right hbt,min_eq_right (hab.le.trans hbt),le_refl]
  have result := advance (F' a) (fun i => F' b i - F' a i) ha
    (sub_nonneg.mpr hab.le) hu he' hi
  simp only [show ∀ a b : ℂ, a+(b-a)=b by intros;ring,show a+(b-a)=b by ring] at result
  exact hb'.not_ge result

end MX81

