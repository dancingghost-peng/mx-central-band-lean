import Unit79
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

def bias (P : Finset ℕ) (r : ZMod g) := (g.totient:ℝ) * column P r - P.card

theorem center [NeZero g] (ha : ∀ p ∈ P, IsUnit (p:ZMod g)) (z : ℝ)
    (hz : ∀ r : ZMod g, IsUnit r → |column P r - z| ≤ A) (hu : IsUnit (p:ZMod g)) :
    |bias P (p:ZMod g)| ≤ (g.totient:ℝ) * (2*A) := by
  have he : bias P (p:ZMod g) =
      ∑ r : (ZMod g)ˣ, (column P (p:ZMod g) - column P r.val) := by
    rw [sum_sub_distrib,column_sum ha,sum_const,nsmul_eq_mul,card_univ,ZMod.card_units_eq_totient]
    rfl
  rw [he]
  apply (abs_sum_le_sum_abs ..).trans
  apply le_trans (b:=∑ _r : (ZMod g)ˣ, 2*A)
  · apply sum_le_sum
    intro r _
    have hv := abs_sub_le (column P (p:ZMod g)) z (column P r.val)
    rw [abs_sub_comm z] at hv
    exact hv.trans ((add_le_add (hz _ hu) (hz r.val r.isUnit)).trans_eq (two_mul _).symm)
  rw [sum_const,nsmul_eq_mul,card_univ,ZMod.card_units_eq_totient]

theorem bias_unit (P : Finset ℕ) (p : ℕ) :
    bias P (p:ZMod 1) = 0 := by
  simp [bias,column,show ∀ i : ℕ, (i:ZMod 1) = 0 from fun _ => Subsingleton.elim _ _]

theorem bias_small (h : Assum H) (hx : H ≤ X) (hu : X < 2*H)
    (hn : MX77.y0 H < N) (hb : N ≤ b) (hb' : b ≤ 2*N)
    (hq : q ∈ Icc 1 X) (hg : (g:ℝ) ≤ gate H) (hd : g ∣ q)
    (hp : IsUnit (p:ZMod g)) :
    |bias (usable X q N b) (p:ZMod g)| ≤ 8*N/logScale H^(3400:ℝ) := by
  have hh := h.env.room.pos
  have h0 := Nat.pos_of_dvd_of_pos hd (mem_Icc.mp hq).1
  by_cases he : g=1
  · subst g;rw [bias_unit,abs_zero];positivity
  have : NeZero g := ⟨h0.ne'⟩
  obtain ⟨z,hz⟩ := keep_columns h hx hu hn hb hb' hq (by omega : 2 ≤ g) hg
  apply (center (fun _ hp => usable_unit hd hp) z hz hp).trans
  apply (mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (Nat.totient_le g)).trans hg)
    (by positivity : 0 ≤ 2*(4*N/logScale H^(4000:ℝ)))).trans
  rw [gate,show (4000:ℝ)=3400+600 by norm_num,Real.rpow_add hh,←div_div,
    ←mul_div_assoc, mul_div_cancel₀ _ (by positivity)]
  exact le_of_eq (by ring)

end MX79

