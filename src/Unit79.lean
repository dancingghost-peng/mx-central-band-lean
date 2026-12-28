import Band79
import Limit79
open Finset Filter
noncomputable section
namespace MX79
open MX Real
open MX53 (tau tn)
open MX76 (U Env slack76 environs)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 20000
variable {H X M N m n p q r g t a b l u i j d : ℕ}
variable {P Q S : Finset ℕ} {G A B : ℝ} {c f : ℕ → ℝ}

def usable (X q N b : ℕ) := clean (X*q) (PrimeBand N b)
theorem usable_eq (X q N b : ℕ) :
    usable X q N b = (clean X (PrimeBand N b)).filter (fun p => p.Coprime q) := by
  ext p
  simp only [usable,clean,mem_filter,Nat.coprime_mul_iff_right,and_assoc]
theorem usable_unit (hg : g ∣ q) (hp : p ∈ usable X q N b) : IsUnit (p : ZMod g) := by
  rw [usable_eq] at hp
  exact (ZMod.isUnit_iff_coprime ..).mpr (Nat.Coprime.of_dvd_right hg (mem_filter.mp hp).2)
theorem column_sum [NeZero g] (ha : ∀ p ∈ P, IsUnit (p:ZMod g)) :
    ∑ z : (ZMod g)ˣ, column P z.val = (P.card:ℝ) := by
  unfold column
  rw [sum_comm]
  apply Eq.trans _ (show (∑ _p ∈ P, (1:ℝ)) = P.card by simp)
  apply sum_congr rfl
  intro p hp
  have hu := ha p hp
  rw [sum_eq_single_of_mem hu.unit (mem_univ _)]
  · simp
  intro x _ hx
  exact if_neg fun he => hx (Units.ext (he.symm.trans hu.unit_spec.symm))

theorem keep_columns (h : Assum H) (hx : H ≤ X) (hu : X < 2*H)
    (hn : MX77.y0 H < N) (hb : N ≤ b) (hb' : b ≤ 2*N)
    (hq : q ∈ Icc 1 X) (hd : 2 ≤ d) (hg : (d:ℝ) ≤ gate H) :
    ∃ z : ℝ, ∀ r : ZMod d, IsUnit r →
      |column (usable X q N b) r - z| ≤ 4*N/logScale H^(4000:ℝ) := by
  obtain ⟨z,hz⟩ := uniform h.env.room h.sw hd hg hn hb hb'
  have hh := correction h hx hu hn hq
  have hh' := mem_Icc.mp hq
  have hp (p : ℕ) (h : p ∈ PrimeBand N b) := (mem_filter.mp h).2
  have ht := no_bad hp (Nat.mul_pos (show 0<X by omega) hh'.1)
  refine ⟨z,fun r hr => ?_⟩
  apply (abs_sub_le _ (column (PrimeBand N b) r) _).trans
  apply (add_le_add ((lost _ (X*q) r).trans (ht.trans hh)) (hz r hr)).trans
  exact le_of_eq (by ring)

end MX79

