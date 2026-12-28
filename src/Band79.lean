import Scale79
import Crest79
import Bad79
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

open MX69 (count initial)
def column (P : Finset ℕ) (r : ZMod d) : ℝ :=
  ∑ p ∈ P, if (p:ZMod d) = r then (1:ℝ) else 0

theorem along (u : ℕ) (r : ZMod d) : column (initial u) r = count u r := by
  rw [column,←sum_filter,sum_const,nsmul_eq_mul,mul_one]
  rfl

theorem difference (hn : 0<N) (hb : N ≤ b) (r : ZMod d) :
    column (PrimeBand N b) r = (count b r:ℝ) - count (N-1) r := by
  have h : PrimeBand N b = initial b \ initial (N-1) := by
    ext p
    simp only [PrimeBand,initial,mem_filter,mem_Icc]
    by_cases hh : p.Prime <;> simp [hh] <;> omega
  have hs : initial (N-1) ⊆ initial b := by
    intro p hp
    obtain ⟨hm,hp⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_range.mpr (by have := mem_range.mp hm;omega),hp⟩
  rw [h,←along,←along,column,column,column,sum_sdiff_eq_sub hs]

theorem uniform (room : MX53.Room H) (h : prefixes H) (hd : 2 ≤ d) (hg : (d:ℝ) ≤ gate H)
    (hn : MX77.y0 H < N) (hb : N ≤ b) (hu : b ≤ 2*N) :
    ∃ z : ℝ, ∀ r : ZMod d, IsUnit r →
      |column (PrimeBand N b) r - z| ≤ 3*N/logScale H^(4000:ℝ) := by
  obtain ⟨y,hy⟩ := h d hd hg (N-1) (by omega)
  obtain ⟨z,hz⟩ := h d hd hg b (by omega)
  refine ⟨z-y,fun r hr => ?_⟩
  rw [difference (by omega) hb,sub_sub_sub_comm]
  apply (abs_sub ..).trans
  apply (add_le_add (hz r hr) (hy r hr)).trans
  rw [←add_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast (show b+(N-1) ≤ 3*N by omega))
    (Real.rpow_nonneg room.pos.le _)

theorem lost (P : Finset ℕ) (X : ℕ) (r : ZMod d) :
    |column (clean X P) r - column P r| ≤ (marked X P).card := by
  have he : column P r = column (clean X P) r + column (marked X P) r :=
    (sum_filter_add_sum_filter_not P (fun p => p.Coprime X)
      (fun p => if (p:ZMod d) = r then (1:ℝ) else 0)).symm
  rw [he,sub_add_cancel_left,abs_neg,column,←sum_filter,sum_const,nsmul_eq_mul,mul_one,
    abs_of_nonneg (Nat.cast_nonneg _)]
  exact Nat.cast_le.mpr (card_filter_le ..)

end MX79

