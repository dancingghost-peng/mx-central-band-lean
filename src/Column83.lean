import Window83
open Finset Filter
noncomputable section
namespace MX83
open MX Real MX79
open MX80 MX81 MX82
open MeasureTheory
open scoped FourierTransform ComplexConjugate
open MX53 (tau tn)
open MX76 (Env slack76 environs)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
variable {H X M N m n p q r g t a b k s w v l u i j d : ℕ}
variable {P Q S : Finset ℕ} {G A B U : ℝ} {c f : ℕ → ℝ}

open MX48 (moduli bands band Qs Ax tile low oriented Perm cut rough)
open MX77 (m0 n0 breadth)
open MX55 (active55 sorted55 perm55)
variable {e : Ax} {a₀ y₀ : Four}

/-- Arithmetic columns after imposing any further support restrictions. -/
def fibre (A : Finset (ℕ × ℕ)) (a : ℕ) := A.filter (fun z => z.1*z.2=a)

theorem column_card {A : Finset (ℕ × ℕ)} (h : MX53.Room H)
    (hs : A ⊆ jAxis H e ×ˢ kAxis H e) (ha : 0<a) (hu : a≤H^3) :
    ((fibre A a).card:ℝ) ≤ MX53.B := by
  rcases (fibre A a).eq_empty_or_nonempty with hem|⟨z,hz⟩
  · rw [hem,card_empty,Nat.cast_zero]
    exact zero_le_one.trans MX53.bp
  obtain ⟨hz₁,hz₂⟩ := mem_filter.mp hz
  obtain ⟨hp,hn⟩ := mem_product.mp (hs hz₁)
  have ht : rough (cut H) a := by
    rw [←hz₂]
    exact MX53.rough_prod (mem_filter.mp hp).2.2 (k_limits hn).2.2.2
  apply le_trans _ (MX53.few (by exact_mod_cast (show 1 < H from h.big)) ha hu ht)
  apply Nat.cast_le.mpr
  apply card_le_card_of_injOn (fun z => z.1)
  · intro z hz
    have he := (mem_filter.mp hz).2
    exact Nat.mem_divisors.mpr ⟨⟨z.2,he.symm⟩,ha.ne'⟩
  intro c hc d hd he
  exact k_unique (mem_filter.mp hc).2 (mem_filter.mp hd).2 ha he

theorem column_bound {A : Finset (ℕ × ℕ)} (h : MX53.Room H)
    (hy : Setup H t B e a₀) (hs : A ⊆ jAxis H e ×ˢ kAxis H e)
    (ha : 0<a) (hu : a≤H^3) (g : ℕ × ℕ → ℂ) (hg : ∀ z∈A, ‖g z‖ ≤ 1) :
    ‖∑ z ∈ fibre A a, (multiplicity H e z.2 : ℂ)*g z‖ ≤ MX53.B^2 := by
  apply (norm_sum_le _ _).trans
  apply le_trans (b:=∑ _z ∈ fibre A a, MX53.B)
  · apply sum_le_sum
    intro z hz
    have hm := (mem_filter.mp hz).1
    obtain ⟨h₁,h₂⟩ := hy.mult z.2 (mem_product.mp (hs hm)).2
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (zero_le_one.trans h₁)]
    exact (mul_le_of_le_one_right (zero_le_one.trans h₁) (hg z hm)).trans h₂
  rw [sum_const,nsmul_eq_mul,sq]
  exact mul_le_mul_of_nonneg_right (column_card h hs ha hu) (zero_le_one.trans MX53.bp)

end MX83

