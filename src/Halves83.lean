import Setup83
import Rect83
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

def kBase (e : Ax) (r : Bool) := if r then 2*kStart e else kStart e
def halfK (H : ℕ) (e : Ax) (r : Bool) :=
  (kAxis H e).filter (fun n => decide (2*kStart e ≤ n) = r)
def halfCell (H X t q : ℕ) (e : Ax) (r : Bool) : ℝ :=
  -(1:ℝ)/4 * ∑ p ∈ jAxis H e, ∑ m ∈ mAxis H e,
    ∑ n ∈ halfK H e r, multiplicity H e n * interval83 H X t q (n*(p*m))

theorem half_inside (r : Bool) (hn : n ∈ halfK H e r) :
    kBase e r ≤ n ∧ n < 2*kBase e r := by
  obtain ⟨ha,hb⟩ := mem_filter.mp hn
  obtain ⟨_,hl,hr,_⟩ := k_limits ha
  cases r
  · have h := of_decide_eq_false hb
    exact ⟨hl,lt_of_not_ge h⟩
  · exact ⟨of_decide_eq_true hb,by simp only [kBase,if_true];omega⟩

theorem halves (H X t q : ℕ) (e : Ax) :
    cell83 H X t q e = halfCell H X t q e true + halfCell H X t q e false := by
  unfold cell83 halfCell
  rw [←mul_add,←sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro p _
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro m _
  simp only [halfK,decide_eq_true_eq,decide_eq_false_iff_not]
  exact (sum_filter_add_sum_filter_not _ _ _).symm

theorem half_gap (hy : Setup H t B e a₀) (hd : d ∈ bands (moduli H X B)) (r : Bool) :
    m0 e ≤ (Qs d).n ∧ logScale H^400 ≤ (↑(kBase e r*(low e).u):ℝ)/(Qs d).n := by
  obtain ⟨hm,hn⟩ := hy.gap X d hd
  refine ⟨hm,hn.trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr ?_) (Nat.cast_nonneg _))⟩
  have ha : kStart e ≤ kBase e r := by unfold kBase;split <;> omega
  exact Nat.mul_le_mul_right _ ha

end MX83

