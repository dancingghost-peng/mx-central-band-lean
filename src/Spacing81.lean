import Count81
import Energy65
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

variable {α : Type} {D : Finset α} {F : α → ℤ}

theorem bucket (hd : 0<d) {i : ℤ} (hi : |(i:ℝ)| ≤ U) :
    (i+⌊U⌋)/(d:ℤ) ∈ Icc 0 ⌊2*U/d⌋ := by
  have hc : |i| ≤ ⌊U⌋ := Int.le_floor.mpr (by simpa using hi)
  have hl : 0 ≤ i+⌊U⌋ := by have := (abs_le.mp hc).1;omega
  refine mem_Icc.mpr ⟨Int.ediv_nonneg hl (by omega),Int.le_floor.mpr ?_⟩
  rw [le_div_iff₀ (by positivity)]
  have hm : (i+⌊U⌋)/(d:ℤ)*d ≤ i+⌊U⌋ := by
    have hu := Int.emod_nonneg (i+⌊U⌋) (by omega : (d:ℤ) ≠ 0)
    rw [mul_comm]
    linarith only [hu,Int.emod_add_mul_ediv (i+⌊U⌋) (d:ℤ)]
  have hm' : (((i+⌊U⌋)/(d:ℤ)*d:ℤ):ℝ) ≤ ↑(i+⌊U⌋) := Int.cast_le.mpr hm
  rw [Int.cast_mul,Int.cast_natCast] at hm'
  apply hm'.trans
  rw [Int.cast_add]
  linarith [(abs_le.mp hi).2,Int.floor_le U]

theorem separate (hu : 0≤U) (hd : 0<d)
    (hi : ∀ x ∈ D, |(F x:ℝ)| ≤ U) (hf : Set.InjOn F D)
    (he : ∀ i ∈ D, ∀ j ∈ D, (d:ℤ) ∣ F i-F j) :
    (D.card:ℝ) ≤ 1+2*U/d := by
  have hu' : 0 ≤ 2*U/d := by positivity
  have ha : D.card ≤ (Icc 0 ⌊2*U/d⌋).card := by
    apply card_le_card_of_injOn (fun i => (F i+⌊U⌋)/(d:ℤ))
    · intro i h
      exact bucket hd (hi i h)
    intro i h j g hx
    dsimp only at hx
    have ht : F i+⌊U⌋ ≡ F j+⌊U⌋ [ZMOD (d:ℤ)] :=
      (Int.modEq_iff_dvd.mpr (he j g i h)).add_right _
    have hy : F i+⌊U⌋ = F j+⌊U⌋ := by
      rw [←Int.emod_add_mul_ediv (F i+⌊U⌋) (d:ℤ),hx,show
        (F i+⌊U⌋)%(d:ℤ) = (F j+⌊U⌋)%(d:ℤ) from ht,Int.emod_add_mul_ediv]
    exact hf h g (add_right_cancel hy)
  apply (Nat.cast_le.mpr ha).trans
  have hn := Int.floor_nonneg.mpr hu'
  rw [Int.card_Icc,←Int.cast_natCast,Int.toNat_of_nonneg (by omega)]
  push_cast
  linarith [Int.floor_le (2*U/d)]

end MX81

