import Laws89
import Powers89
open Finset Filter Real
noncomputable section
namespace MX89
open MX MX19 MX48 MX53
open scoped Classical Topology
set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 16000
variable {H X q t l n d m p v i j r k N : ℕ} {Q S : Finset ℕ} {B Z : ℝ}

variable {M : ℕ → ℕ → ℝ} {C : ℝ}
open MX88 (envelope)
def curves (H j : ℕ) (Q : Finset ℕ) (M : ℕ → ℕ → ℝ) (C : ℝ) :=
  ∀ d ∈ Icc 1 (D0 H),
    (∑ q ∈ Q, envelope (free j) M (H/d) q) * (d:ℝ) ≤ C * gain H

theorem two (h : Range H B) (hq : Q ⊆ moduli H X B)
    (law : pairLaw j M C) : curves H j Q M (2*C) := by
  intro d hd
  obtain ⟨hc,hm,he⟩ := law
  have hp := hOne h
  have hC : (Q.card:ℝ) ≤ P H := by
    apply Nat.cast_le.mpr
    apply (card_le_card (supportedQ h hq)).trans
    rw [Nat.card_Icc];omega
  have point (q : ℕ) (ha : q ∈ Q) :
      envelope (free j) M (H/d) q ≤
        2*C*((H:ℝ)^(1/3:ℝ)*(H:ℝ)^(1/1000:ℝ)) := by
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp (supportedQ h hq ha)
    have hq' : (q:ℝ) ≤ (H:ℝ)^(501/1000:ℝ) :=
      (Nat.cast_le.mpr h₂).trans (Nat.floor_le (by positivity))
    have hr : (q:ℝ)^(1/2:ℝ) ≤ (H:ℝ)^(1/3:ℝ) := by
      refine (rpow_le_rpow (by positivity) hq' (by norm_num : (0:ℝ) ≤ 1/2)).trans ?_
      rw [←rpow_mul (by positivity)]
      exact rpow_le_rpow_of_exponent_le hp (by norm_num)
    refine envelope_le (by positivity) (hm q) ?_
    intro u hu a hv
    obtain ⟨hl,ht⟩ := mem_Icc.mp hu
    have hw : (u:ℝ) ≤ H := Nat.cast_le.mpr (ht.trans (Nat.div_le_self ..))
    refine (he q u h₁ hl a hv).trans ?_
    calc
      _ ≤ C*((H:ℝ)^(1/3:ℝ)+(H:ℝ)^(1/3:ℝ))*(H:ℝ)^(1/1000:ℝ) := by
        exact mul_le_mul (mul_le_mul_of_nonneg_left (add_le_add
          (rpow_le_rpow (by positivity) hw (by norm_num)) hr) hc)
          (rpow_le_rpow (by positivity) hw (by norm_num)) (by positivity) (by positivity)
      _ = _ := by ring
  have ht := sum_le_sum point
  rw [sum_const,nsmul_eq_mul] at ht
  refine (mul_le_mul_of_nonneg_right (ht.trans (mul_le_mul_of_nonneg_right hC (by positivity)))
    (Nat.cast_nonneg d)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (pair_exp h hd) (by positivity : 0≤2*C))
  exact le_of_eq (by ring)

theorem three (law : HB) :
    ∃ (M : ℕ → ℕ → ℝ) (C : ℝ), 0 ≤ C ∧ ∀ {H X : ℕ} {B : ℝ} {Q : Finset ℕ},
      Range H B → Q ⊆ moduli H X B → curves H 3 Q M C := by
  obtain ⟨M,C,hc,hm,law⟩ := law
  refine ⟨M,C,hc,?_⟩
  intro H X B Q h hq d hd
  have ha := (lengths h hd).1
  have hp := pLower h
  obtain ⟨E,he,hu⟩ := law (H/d) (P H) (hp.trans ha) (by omega) ha
  have ht : (∑ q ∈ Q, envelope (free 3) M (H/d) q) ≤ ∑ q ∈ Icc 2 (P H), E q := by
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (supportedQ h hq) fun q hv _ => (he q hv).1)
    apply sum_le_sum
    intro q hv
    have hh := he q (supportedQ h hq hv)
    exact envelope_le hh.1 (hm q) hh.2
  refine (mul_le_mul_of_nonneg_right (ht.trans hu) (Nat.cast_nonneg d)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (triple_exp h hd) hc)
  exact le_of_eq (by ring)

theorem free_price (h : Range H B) (hj : 1 ≤ j) (hu : j≤3) (hc : 0 ≤ C)
    (he : curves H j Q M C) :
    freeBill H j Q M ≤ (64*C)*fee H := by
  have hl := h.a.room.pos
  have hd := h.a.dt
  have hdh : D0 H ≤ H := (lengths h (d:=D0 H) (mem_Icc.mpr ⟨hd.le,le_rfl⟩)).2.1
  have hx : log (D0 H) ≤ logScale H :=
    (log_le_log (by positivity) (Nat.cast_le.mpr hdh)).trans h.a.room.lo
  have harm' : (∑ d ∈ Icc 1 (D0 H), tau d^2 / d) ≤ (2*logScale H)^4 :=
    (harm _ _).trans (pow_le_pow_left₀
      (by linarith [log_nonneg (by exact_mod_cast hd.le : (1:ℝ)≤D0 H)] : 0≤1+log (D0 H))
      (by linarith [h.a.room.oneL] : 1+log (D0 H) ≤ 2*logScale H) _)
  have hg : 0 ≤ gain H := by unfold gain;positivity
  calc
    _ ≤ ∑ d ∈ Icc 1 (D0 H), (tau d^2 / d) * (4*(C*gain H)) := by
      apply sum_le_sum
      intro d hD
      have dp : 0 < d := (mem_Icc.mp hD).1
      have bound : |weights89 H j d| ≤ tau d^2 :=
        (major (Zed H) j d).trans (major_three hj hu dp)
      have u := (le_div_iff₀ (by positivity : 0<(d:ℝ))).mpr (he d hD)
      have hp := sum_nonneg (s:=Q) (fun q _ => MX88.env_nonneg (free j) M (H/d) q)
      refine (mul_le_mul bound (mul_le_mul_of_nonneg_left u (by norm_num : (0:ℝ)≤4))
        (by positivity) (sq_nonneg _)).trans ?_
      exact le_of_eq (by ring)
    _ ≤ _ := by
      rw [←sum_mul]
      refine (mul_le_mul_of_nonneg_right harm' (by positivity)).trans ?_
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (shrink h) (by positivity : 0≤64*C))
      exact le_of_eq (by ring)
end MX89
#print axioms MX89.free_price
