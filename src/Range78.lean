import Cells78
open Finset Filter
noncomputable section
namespace MX78
open MX MX19 MX19.Estimate MX19.Estimate.Spec
open MX48 (tile low high Ax oriented Perm moduli bands band)
open MX55 (active55 size)
open MX72 (keep Central)
open Real
open scoped FourierTransform Classical ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 20000
variable {H d X M N k j D p r t n m l u q v Y R Z w y z W : ℕ}
variable {e : Ax} {x : Four} {B : ℝ} {P Q : Finset ℕ}
open MX77 (m0 n0 J bigAt colsAt freeCost y0 d0 breadth admissible)
open MX48 (cut rough)
variable {A : Finset Four} {a b : Four}
variable {K : ℝ} {z : Row} {i : ℕ}

theorem key_count (h : MX53.Room H) (hk : 0<K) (X : ℕ) :
    ((keys H X K).card:ℝ) ≤ K * logScale H + 1 := by
  have hs : keys H X K ⊆ range (⌊K * logScale H⌋₊ + 1) := by
    intro i hi
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hi
    have h1 := (mem_filter.mp hp).2.1.pos
    have h2 := ((prime_test h1).mp hp).2.1
    apply mem_range.mpr
    apply Nat.lt_succ_of_le
    apply Nat.floor_mono
    apply mul_le_mul_of_nonneg_left _ hk.le
    have he : cut H ≤ (H:ℝ) :=
      Real.rpow_le_self_of_one_le (by exact_mod_cast (show 1 ≤ H by have := h.big;omega)) (by norm_num)
    exact (log_le_log (by positivity) (h2.trans he)).trans h.lo
  have hc := card_le_card hs
  rw [card_range] at hc
  apply (Nat.cast_le.mpr hc).trans
  rw [Nat.cast_add,Nat.cast_one]
  exact add_le_add_left (Nat.floor_le (mul_nonneg hk.le h.pos.le)) _

theorem prime_ratio (hk : 2 ≤ K) (hp : p ∈ bucket H X K i) (hq : q ∈ bucket H X K i) :
    q ≤ 2*p := by
  have h1 := (mem_filter.mp (mem_filter.mp hp).1).2.1.pos
  have h2 := (mem_filter.mp (mem_filter.mp hq).1).2.1.pos
  have h3 := spread (by linarith : 0<K) h1 h2 ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm)
  by_contra! he
  have he' : 2*(p:ℝ) < q := by exact_mod_cast he
  nlinarith [Nat.cast_nonneg (α:=ℝ) p]

theorem prime_interval (hi : i ∈ keys H X K) (hk : 0<K) :
    ∃ a b : ℕ, y0 H < a ∧ a ≤ b ∧ (b:ℝ) ≤ cut H ∧
      bucket H X K i = (Icc a b).filter (fun p => p.Prime ∧ p.Coprime X) := by
  let P := bucket H X K i
  have hn : P.Nonempty := by
    obtain ⟨p,hp,he⟩ := mem_image.mp hi
    exact ⟨p,mem_filter.mpr ⟨hp,he⟩⟩
  let a := P.min' hn
  let b := P.max' hn
  have ha : a∈P := min'_mem _ _
  have hb : b∈P := max'_mem _ _
  have h1 := (mem_filter.mp (mem_filter.mp ha).1).2.1.pos
  have h2 := (mem_filter.mp (mem_filter.mp hb).1).2.1.pos
  have hl := ((prime_test h1).mp (mem_filter.mp ha).1).1
  have hu := ((prime_test h2).mp (mem_filter.mp hb).1).2.1
  refine ⟨a,b,hl,min'_le P b hb,hu,?_⟩
  ext p
  constructor
  · intro hp
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨min'_le P p hp,le_max' P p hp⟩,
      (mem_filter.mp (mem_filter.mp hp).1).2⟩
  intro hp
  obtain ⟨hs,hp⟩ := mem_filter.mp hp
  obtain ⟨hm,hr⟩ := mem_Icc.mp hs
  exact mem_filter.mpr ⟨(prime_test hp.1.pos).mpr ⟨hl.trans_le hm,(Nat.cast_le.mpr hr).trans hu,hp⟩,
    le_antisymm ((monotone_cell hk hp.1.pos hr).trans_eq (mem_filter.mp hb).2)
      ((mem_filter.mp ha).2.symm.trans_le (monotone_cell hk h1 hm))⟩
end MX78
