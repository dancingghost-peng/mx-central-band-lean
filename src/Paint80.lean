import Sum80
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

def mask (S : Finset ℕ) (F : Kernel) : Kernel := fun q d p r =>
  if p ∈ S ∧ r ∉ S then F q d p r else 0

theorem colored_card (hp : p ∈ P) (hr : r ∈ P) (hne : p ≠ r) :
    4*(P.powerset.filter (fun S => p ∈ S ∧ r ∉ S)).card = P.powerset.card := by
  have he : (P.powerset.filter (fun S => p ∈ S ∧ r ∉ S)) =
      ((P.erase p).erase r).powerset.image (insert p) := by
    ext S
    rw [mem_filter,mem_powerset,mem_image]
    constructor
    · rintro ⟨hs,hp',hr'⟩
      refine ⟨S.erase p,mem_powerset.mpr ?_,insert_erase hp'⟩
      intro i hi
      obtain ⟨ha,hb⟩ := mem_erase.mp hi
      exact mem_erase.mpr ⟨by rintro rfl; contradiction,mem_erase.mpr ⟨ha,hs hb⟩⟩
    rintro ⟨T,hT,rfl⟩
    have ht := mem_powerset.mp hT
    refine ⟨insert_subset hp (fun i hi => (mem_erase.mp (mem_erase.mp (ht hi)).2).2),
      mem_insert_self ..,?_⟩
    intro hx
    exact (mem_erase.mp (ht ((mem_insert.mp hx).resolve_left hne.symm))).1 rfl
  rw [he,card_image_of_injOn,card_powerset,card_powerset]
  · have hx := card_erase_add_one hp
    have hy := card_erase_add_one (mem_erase.mpr ⟨hne.symm,hr⟩)
    rw [←hx,←hy,pow_succ,pow_succ]
    ring
  intro S hS T hT he
  have hs : p ∉ S := fun h => (mem_erase.mp (mem_erase.mp (mem_powerset.mp hS h)).2).1 rfl
  have ht : p ∉ T := fun h => (mem_erase.mp (mem_erase.mp (mem_powerset.mp hT h)).2).1 rfl
  simpa [hs,ht] using congrArg (fun U : Finset ℕ => U.erase p) he

theorem mask_sum (hp : p ∈ P) (hr : r ∈ P) (hne : p ≠ r) (F : Kernel) (q d : ℕ) :
    ∑ S ∈ P.powerset, 4 * mask S F q d p r = (P.powerset.card:ℝ) * F q d p r := by
  have hh := congrArg (fun n : ℕ => (n:ℝ)) (colored_card hp hr hne)
  simp only [Nat.cast_mul,Nat.cast_ofNat] at hh
  rw [←mul_sum]
  simp only [mask,←sum_filter,sum_const,nsmul_eq_mul,←mul_assoc,hh]

end MX80

