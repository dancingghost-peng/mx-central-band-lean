import Published83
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

def flipKey (a : Key) : Key := (a.1,a.2.1,-a.2.2)
def flipWeight (F : Key → ℂ) (a : Key) := conj (F (flipKey a))

theorem undo_flip (a : Key) : flipKey (flipKey a) = a := by simp [flipKey]
theorem flip_inj : Function.Injective flipKey := Function.LeftInverse.injective undo_flip

theorem flip_support {K : Finset Key} {R S₀ Y : ℝ}
    (h : PaperSupport X R S₀ Y false K) :
    PaperSupport X R S₀ Y true (K.image flipKey) := by
  intro q hq
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hq
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉⟩ := h a ha
  have hm : ¬0<a.2.2 := of_decide_eq_false h₇
  exact ⟨h₁,h₂,h₃,h₄,neg_ne_zero.mpr h₅,by simpa only [flipKey,Int.cast_neg,abs_neg] using h₆,
    decide_eq_true (show 0 < -a.2.2 by omega),h₈,h₉⟩

theorem flip_twist (X : ℕ) (i : Site) (a : Key) :
    twist X i (flipKey a) = conj (twist X i a) := by
  simp only [twist,flipKey,Int.cast_neg,mul_neg,neg_mul,neg_div]
  split
  · rw [AddChar.map_neg_eq_inv,Circle.coe_inv_eq_conj]
  exact (map_zero _).symm

theorem flip_inner (X : ℕ) (z : Block) (a : Key) :
    inner82 X z (flipKey a) = conj (inner82 X z a) := by
  simp only [inner82,Complex.conj_tsum,map_mul,Complex.conj_ofReal,flip_twist]

theorem flip_five (X : ℕ) (z : Block) (K : Finset Key) (F : Key → ℂ) :
    five X z (K.image flipKey) (flipWeight F) = conj (five X z K F) := by
  rw [five,five,sum_image flip_inj.injOn,map_sum]
  simp only [flipWeight,undo_flip,flip_inner,map_mul]

theorem flip_l2 (K : Finset Key) (F : Key → ℂ) :
    l2 (K.image flipKey) (flipWeight F) = l2 K F := by
  rw [l2,l2,sum_image flip_inj.injOn]
  simp [flipWeight,undo_flip]

theorem flip_restricted (K : Finset Key) (F : Key → ℂ) (m : ℕ) :
    restricted (K.image flipKey) (flipWeight F) m = restricted K F m := by
  rw [restricted,restricted,sum_filter,sum_filter,sum_image flip_inj.injOn]
  simp only [flipWeight,undo_flip]
  simp [flipKey]

end MX83

