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

/-- The image indexes exactly the entries of the paper's sequence b(n m,r,s)
    that may be nonzero, with (r,s) kept fixed. -/
def divKeys (K : Finset Key) (m : ℕ) :=
  (K.filter (fun a => (m:ℤ) ∣ a.2.2)).image (fun a => (a.1,a.2.1,a.2.2/(m:ℤ)))
def timesKey (m : ℕ) (a : Key) : Key := (a.1,a.2.1,a.2.2*m)

theorem exact_product (m : ℕ) (a : Key) (ha : (m:ℤ) ∣ a.2.2) :
    timesKey m (a.1,a.2.1,a.2.2/(m:ℤ)) = a := by
  simp only [timesKey,Int.ediv_mul_cancel ha,Prod.mk.eta]

theorem compressed (K : Finset Key) (F : Key → ℂ) (m : ℕ) :
    l2 (divKeys K m) (F ∘ timesKey m) = restricted K F m := by
  unfold divKeys l2 restricted
  have hi : Set.InjOn (fun a : Key => (a.1,a.2.1,a.2.2/(m:ℤ)))
      (↑(K.filter (fun a => (m:ℤ) ∣ a.2.2)) : Set Key) := by
    intro a ha b hb he
    have hh := congrArg (timesKey m) he
    rwa [exact_product _ _ (mem_filter.mp ha).2,exact_product _ _ (mem_filter.mp hb).2] at hh
  rw [sum_image hi]
  apply sum_congr rfl
  intro a ha
  rw [Function.comp_apply,exact_product _ _ (mem_filter.mp ha).2]

theorem axis83 {K : Finset Key} {R S₀ Y : ℝ}
    (h : PaperSupport X R S₀ Y true K) (hm : 0<m) :
    PaperSupport X R S₀ (Y/m) true (divKeys K m) := by
  intro a ha
  obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
  obtain ⟨hh,hd⟩ := mem_filter.mp hb
  obtain ⟨h₁,h₂,h₃,h₄,_,h₆,h₇,h₈,h₉⟩ := h b hh
  have ht := Int.ediv_mul_cancel hd
  have hp : 0<b.2.2 := of_decide_eq_true h₇
  have hq : 0<b.2.2/(m:ℤ) := by
    apply pos_of_mul_pos_left _ (Int.natCast_nonneg m)
    rwa [ht]
  refine ⟨h₁,h₂,h₃,h₄,hq.ne',?_,decide_eq_true hq,h₈,h₉⟩
  change |((b.2.2/(m:ℤ):ℤ):ℝ)| ≤ _
  rw [le_div_iff₀ (by positivity)]
  have ht' : ((b.2.2/(m:ℤ):ℤ):ℝ)*(m:ℝ) = b.2.2 := by exact_mod_cast ht
  rw [abs_of_pos (by exact_mod_cast hq),ht']
  exact (le_abs_self _).trans h₆

end MX83

