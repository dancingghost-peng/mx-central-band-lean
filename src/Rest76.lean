import Unit76
import Squares76
open Finset Filter
noncomputable section
namespace MX76
open MX MX19 MX19.Estimate MX19.Estimate.Spec
open MX72 (centralTags keep)
open MX75 (mass)
open Real
open scoped FourierTransform Classical ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 20000
variable {H d X M N l u R Z r W k t Y v n m p q : ℕ} {P Q : Finset ℕ} {B : ℝ}

open MX72 (carrier pass)
variable {S : Finset Four} {x : Four}

open MX73 (once goodV)
open MX75 (chosen)
open MX72 (switched)
variable {y z w a b i j : ℕ}

def residual (Y Z q : ℕ) := ∀ p ∈ Icc (Y+1) Z, ¬ once q p
def base (Y Z : ℕ) (Q : Finset ℕ) := Q.filter (residual Y Z)
def clearQ (Y Z : ℕ) (Q : Finset ℕ) := Q.filter (clean Y Z)
theorem dichotomy (ha : residual Y Z q) (hn : ¬ bad Y q) : clean Y Z q := by
  intro p hp hl hu hd
  exact ha p (mem_Icc.mpr ⟨hl,hu⟩) ⟨hp,hd,fun hv => hn ⟨p,hl,hv⟩⟩

theorem decompose (hq : Q ⊆ Icc l u) (hc : ∀ q ∈ Q, X.Coprime q) :
    Q.filter (fun q => ¬residual Y Z q) ⊆ goodV X l u (Y+1) Z := by
  intro q h
  obtain ⟨hq',hh⟩ := mem_filter.mp h
  refine mem_filter.mpr ⟨hq hq',hc q hq',?_⟩
  by_contra ht
  exact hh fun p hp hm => ht ⟨p,hp,hm⟩

theorem leftover (a : MX53.Room H) (hy : 1 < Y) (hz : 0 < Z)
    (hu : u ≤ (Z+1)^r) (hq : Q ⊆ Icc 1 u)
    (ha : ∀ q ∈ Q, residual Y Z q) (hc : ∀ q ∈ Q, cubeless q)
    (hl : ∀ q ∈ Q, logScale H/4 ≤ log q) :
    (Q.card:ℝ) ≤ clearBill H u Y r + loss Y u := by
  have hs : Q ⊆ clearQ Y Z Q ∪ excluded Y u := by
    intro q h
    by_cases hb : bad Y q
    · exact mem_union_right _ (mem_filter.mpr ⟨hq h,hb⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨h,dichotomy (ha q h) hb⟩)
  apply (Nat.cast_le.mpr ((card_le_card hs).trans (card_union_le ..))).trans
  rw [Nat.cast_add]
  have h1 : clearQ Y Z Q ⊆ Q := filter_subset _ _
  exact add_le_add (count_clear a hy hz hu (h1.trans hq)
    (fun _ h => (mem_filter.mp h).2) (fun q h => hc q (h1 h)) (fun q h => hl q (h1 h)))
    (square_count (by omega) u)

def taxCost (H l u Y r z : ℕ) (B : ℝ) :=
  MX72.C0 H B * ((clearBill H u Y r + loss Y u)*(MX75.budgetPhi z / l))

theorem all_tax (h : MX53.Room H) (ht : t ≤ H/2) (hy : 1 < Y) (hz : 0 < Z)
    (hu : u ≤ (Z+1)^r) (hq : Q ⊆ Icc l u)
    (ha : ∀ q ∈ Q, residual Y Z q) (hc : ∀ q ∈ Q, cubeless q)
    (hl : ∀ q ∈ Q, logScale H/4 ≤ log q)
    (hj : 1 < z) (hi : 1 ≤ log z) (hm : log H ≤ z) (hp : 0 < l)
    (hb : u ≤ H) (X : ℕ) (B : ℝ) :
    ((pool H X t B).card:ℝ) * (∑ q ∈ Q, 1/(q.totient:ℝ)) ≤ taxCost H l u Y r z B := by
  have h0 := pool_bound h ht X B
  have he : Q ⊆ Icc 1 u := hq.trans (Icc_subset_Icc_left hp)
  apply mul_le_mul h0 _ (by positivity) ((Nat.cast_nonneg _).trans h0)
  apply (tax hj hi hm hp hb hq).trans
  have : 0 ≤ log z := by linarith
  exact mul_le_mul_of_nonneg_right (leftover h hy hz hu he ha hc hl)
    (by unfold MX75.budgetPhi;positivity)

end MX76
