import Divider81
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
variable {x y x' y' : Trip} {z z' : Trip × Trip} {D : Finset (Trip × Trip)}

def hits (N : ℕ) := Icc 1 (2*N)
def goodPairs (N : ℕ) :=
  (hits N ×ˢ hits N).filter fun z => z.1 ≠ z.2
theorem hits_card (N : ℕ) : (hits N).card = 2*N := by simp [hits,Nat.card_Icc]
theorem good_card (N : ℕ) : ((goodPairs N).card:ℝ) ≤ 4*(N:ℝ)^2 := by
  apply (Nat.cast_le.mpr (card_le_card (filter_subset ..))).trans
  rw [card_product,hits_card];push_cast;exact le_of_eq (by ring)
theorem gap_count (N : ℕ) (hm : 0<m) :
    ∑ z ∈ goodPairs N, ((m.gcd (diff z.1 z.2)):ℝ) ≤ 8*(N:ℝ)^2*tau m := by
  let F := fun z : ℕ × ℕ => (z.1,diff z.1 z.2, decide (z.1≤z.2))
  let D := hits N ×ˢ Ioc 0 (2*N) ×ˢ (univ : Finset Bool)
  have hi : Set.InjOn F (goodPairs N) := by
    rintro ⟨p,r⟩ _ ⟨p',r'⟩ _ he
    simp only [F,diff,Prod.mk.injEq,decide_eq_decide] at he
    exact Prod.ext he.1 (by dsimp;omega)
  have hs : (goodPairs N).image F ⊆ D := by
    intro z hz
    obtain ⟨⟨p,r⟩,ha,rfl⟩ := mem_image.mp hz
    simp only [goodPairs,mem_filter,mem_product,hits,mem_Icc] at ha
    simp only [F,diff,D,mem_product,mem_Ioc,mem_univ,hits,mem_Icc]
    exact ⟨ha.1.1,⟨by omega,by omega⟩,trivial⟩
  let v := fun z : ℕ × ℕ × Bool => ((m.gcd z.2.1):ℝ)
  change ∑ z ∈ goodPairs N, v (F z) ≤ _
  rw [←sum_image hi]
  apply (sum_le_sum_of_subset_of_nonneg hs (fun i _ _ => by unfold v;positivity)).trans
  have h : ∑ j ∈ Ioc 0 (2*N), ((m.gcd j):ℝ) ≤ tau m*(2*N) := by
    simp only [tau,Nat.gcd_comm m]
    exact_mod_cast MX65.gcdGaps (2*N) m hm
  simp only [D,sum_product,v,sum_const,nsmul_eq_mul,hits_card,
    show (univ : Finset Bool).card = 2 by decide,←mul_sum]
  push_cast
  apply le_trans _ (show (2*(N:ℝ))*(2*(tau m*(2*N))) ≤ 8*(N:ℝ)^2*tau m by exact le_of_eq (by ring))
  gcongr

end MX81

