import Keep24
import Drop24
import Continuous24
open Finset
open MeasureTheory Real FourierTransform
open scoped FourierTransform ContDiff
noncomputable section
namespace MX19
set_option autoImplicit false
set_option maxHeartbeats 2200000
open MX18
open Filter
open MX
open scoped Classical
namespace Estimate

variable {X P r s : ℕ} {D S : Finset ℕ} {v w : ℕ → ℂ} {Y Z H B : ℝ}
structure Domain (X P s : ℕ) (D S : Finset ℕ) (Y Z : ℝ) : Prop where
  hx : 0 < X
  hp : 0 < P
  hs : 0 < s
  hy : 0 < Y
  hz : 0 < Z
  left : ∀ d ∈ D, 0 < d ∧ (d:ℝ) ≤ 2*Z ∧ d ≤ X ∧ P.Coprime (X*d)
  right : ∀ l ∈ S, 0 < l ∧ (l:ℝ) ≤ 2*Y ∧ l ≤ X
  short : (D.card:ℝ)*(2*Y) ≤ (P:ℝ)^2

structure Old (I : Finset ℕ) (M R : ℕ) (C : ℝ) (c : ℕ → ℕ → ℂ) : Prop where
  pos : 0 < R
  dvd : M ∣ R
  nn : 0 ≤ C
  xi : ∀ i ∈ I, ∀ b ∈ M.divisors,
    ‖c i b‖^2 ≤ C^2 * ((b:ℝ)^2/M * ((M:ℝ)/b)^(7/32:ℝ)) / R

theorem Old.coef {I : Finset ℕ} {M R : ℕ} {C : ℝ} {c : ℕ → ℕ → ℂ}
    (h : Old I M R C c) (i : ℕ) (hi : i ∈ I) (b : ℕ) (hb : b ∈ M.divisors) :
    ‖c i b‖ ≤ oldFee C R b :=
  norm_old (Nat.pos_of_mem_divisors hb) (Nat.mem_divisors.mp hb).1
    (Nat.pos_of_dvd_of_pos h.dvd h.pos) C h.nn (h.xi i hi b hb)

/-- Each constructor specifies single-column or single-entry data.
H controls constants only, B controls the scalar transform only. -/
inductive Piece (X P s r : ℕ) (D S : Finset ℕ) (Y Z H B : ℝ) (v w : ℕ → ℂ) :
    (ℕ → ℕ → ℂ) → ℝ → Prop
  | keep {q M R : ℕ} {p : Test} {C κ : ℝ} {f : NewLevel q}
      {bx : MX18.Box q P r Y Z D S p} {c : ℕ → ℕ → ℂ} {h : ℕ → ℂ}
      (lev : q*R = s*P) (uk : RawKeep f bx X κ)
      (a : ℤ) (hw : w = axisWeight p Y r a)
      (amp : ∀ l ∈ S, ‖p.read (l/Y)‖ ≤ 1)
      (old : Old f.I M R C c)
      (hh : ∀ i ∈ f.I, ‖h i‖ ≤ B)
      (caps : nOld M X * (C^2*κ) ≤ H) :
      Piece X P s r D S Y Z H B v w (matrix (core f) M c h)
        (B * invoice q M X (oldFee C R) (retainFee f bx 1 X))
  | small {q M R δ : ℕ} {C U C₀ : ℝ} {f : Family q}
      {c : ℕ → ℕ → ℂ} {h : ℕ → ℂ}
      (ls : Sieve f X C U) (nn : 0 ≤ C)
      (u : Layer q X P s R M D δ)
      (old : Old f.I M R C₀ c)
      (hh : ∀ i ∈ f.I, ‖h i‖ ≤ B)
      (caps : nOld M X * (C₀^2*(C*thinFee U Y Z δ s P)) ≤ H) :
      Piece X P s r D S Y Z H B v w (matrix f M c h)
        (B * invoice q M X (oldFee C₀ R) (lsFee q C U D S v w X))
  | eis {M : ℕ} {C V : ℝ} {u : ℕ → ℂ} {h : ℂ}
      (E : Eisenstein M (s*P) C u) (hm : 0 < M) (hm' : M ∣ s*P)
      (hh : ‖h‖ ≤ B) (hC : 0 ≤ C) (hV : 0 ≤ V)
      (td : ∀ d ∈ D, C*M.divisors.card*(X*d).divisors.card ≤ V)
      (tl : ∀ l ∈ S, C*M.divisors.card*l.divisors.card ≤ V)
      (caps : V^2*(s*P).divisors.card ≤ H) :
      Piece X P s r D S Y Z H B v w (eisMat (fun n => h*u n) u) (eCost D S P s w B V)

theorem Piece.bound {A : ℕ → ℕ → ℂ} {fee : ℝ}
    (d : Domain X P s D S Y Z) (hb : 0 ≤ B)
    (hv : ∀ i ∈ D, ‖v i‖ ≤ 1) (hw : ∀ i ∈ S, ‖w i‖ ≤ 1)
    (h : Piece X P s r D S Y Z H B v w A fee) :
    Branch X D S v w A fee ∧ 0 ≤ fee ∧ fee ≤ B * (H * eight D X P r Y Z) := by
  have hd (i : ℕ) (hi : i ∈ D) := (d.left i hi).1
  have hs (i : ℕ) (hi : i ∈ S) := (d.right i hi).1
  have he := eight_nn D X P r Y Z
  have aux : Branch X D S v w A fee := by
    cases h with
    | keep lev uk a eq amp old hh caps =>
      exact Branch.keep _ _ a eq amp _ _ _ old.coef
        (fun _ _ => mul_nonneg old.nn (Real.sqrt_nonneg _)) hh hb
    | small ls nn u old hh caps =>
      exact Branch.sieve _ ls (fun i h => ⟨hd i h,(d.left i h).2.2.1⟩)
        (fun i h => ⟨hs i h,(d.right i h).2.2⟩) _ _ _ old.coef
        (fun _ _ => mul_nonneg old.nn (Real.sqrt_nonneg _)) hh hb
    | eis E hm hm' hh hC hV td tl caps =>
      exact eis_branch v E d.hx d.hp d.hs (fun i h => ⟨hd i h,(d.left i h).2.2.2⟩)
        hs hm hm' hh hC td tl
  refine ⟨aux,(norm_nonneg _).trans (aux.bound d.hx hv),?_⟩
  cases h with
  | keep lev uk a eq amp old hh caps =>
    apply mul_le_mul_of_nonneg_left _ hb
    apply (uk.all _ old.pos old.dvd).trans
    rw [← mul_assoc _ _ (eight ..),← mul_assoc]
    exact mul_le_mul_of_nonneg_right caps he
  | small ls nn u old hh caps =>
    apply mul_le_mul_of_nonneg_left _ hb
    apply (u.all _ nn ls.nn d.hy d.hz d.hx hv hw
      (fun i h => ⟨hd i h,(d.left i h).2.1⟩)
      (fun i h => ⟨hs i h,(d.right i h).2.1⟩)).trans
    rw [← mul_assoc]
    refine (mul_le_mul_of_nonneg_right caps (Real.sqrt_nonneg _)).trans ?_
    have ht := ls.nn
    have hy := d.hy
    have hz := d.hz
    have hH : 0 ≤ H := le_trans (by unfold nOld thinFee; positivity) caps
    exact mul_le_mul_of_nonneg_left (base_le D X P r d.hy.le) hH
  | eis E hm hm' hh hC hV td tl caps =>
    rw [eCost,← mul_sum,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hb
    exact (continuous_fee d.hp d.hs d.hy hV (fun l h => ⟨hs l h,(d.right l h).2.1⟩)
      hw d.short).trans (mul_le_mul_of_nonneg_right caps he)

end Estimate
end MX19
