import RetainJoin19
open Finset
noncomputable section
namespace MX19
set_option autoImplicit false
set_option maxHeartbeats 2000000
open MX18
open scoped ContDiff

variable {level P r x : ℕ} {D S : Finset ℕ} {Y Z V : ℝ} {p : Test}

theorem slice_total (D E : Finset ℕ) {U : ℕ}
    (hd : ∀ d ∈ D, 0 < d ∧ d.divisors.card ≤ U) :
    (∑ e ∈ E, ((slice D e).card:ℝ)) ≤ (D.card:ℝ)*U := by
  exact_mod_cast slice_count D E hd

theorem coupled_count (D S E : Finset ℕ) {U W : ℕ}
    (hd : ∀ d ∈ D, 0 < d ∧ d.divisors.card ≤ U)
    (hs : ∀ l ∈ S, 0 < l ∧ l.divisors.card ≤ W) :
    (∑ e ∈ E, Real.sqrt ((slice D e).card:ℝ) * Real.sqrt ((slice S e).card:ℝ)) ≤
      Real.sqrt (((D.card:ℝ)*U)*(S.card* (W:ℝ))) := by
  apply Real.le_sqrt_of_sq_le
  apply (sum_mul_sq_le_sq_mul_sq E (fun e => Real.sqrt ((slice D e).card:ℝ))
      (fun e => Real.sqrt ((slice S e).card:ℝ))).trans
  simp only [Real.sq_sqrt (Nat.cast_nonneg _)]
  exact mul_le_mul (slice_total D E hd) (slice_total S E hs)
    (sum_nonneg fun _ _ => by positivity) (by positivity)

namespace NewLevel
variable (f : NewLevel level) (b : MX18.Box level P r Y Z D S p)
def firstFactor (x : ℕ) (V : ℝ) :=
  Real.sqrt (f.pointPrice x * diagonalT f.T * b.W * V^2 / floorT)
def secondFactor (x : ℕ) :=
  Real.sqrt (f.pointPrice x * |32*((b.L:ℝ)+1)*b.U*tauMax b.N*testCost p p.dual f.C / P| *
    (Y^2+4*r*Z*Y) / floorT)

theorem block_charge (hx : 0 < x) (V : ℝ) {e : ℕ} (he : 0 < e) :
    Real.sqrt (f.pointPrice x * f.price (shrink b he he) V) ≤
      f.firstFactor b x V * (Real.sqrt ((slice D e).card:ℝ)*Real.sqrt ((slice S e).card:ℝ)) +
      f.secondFactor b x * (slice D e).card := by
  have hp : 0 ≤ f.pointPrice x := (sum_nonneg fun i hi =>
    mul_nonneg (f.hw i hi) (sq_nonneg _)).trans (f.point hx)
  have h₁ := b.pos.1
  have h₂ := b.pos.2.1
  have hf := floorT_pos
  have hg := diag_pos f.T
  have he' : (1:ℝ) ≤ e := by exact_mod_cast he
  have hY := div_le_self h₁.le he'
  have hZ := div_le_self h₂.le he'
  have h0 : Y/(e:ℝ) ≥ 0 := by positivity
  have h' : Z/(e:ℝ) ≥ 0 := by positivity
  have ha : (Y/(e:ℝ))^2+4*r*(Z/(e:ℝ))*(Y/(e:ℝ)) ≤ Y^2+4*r*Z*Y := by gcongr
  let a := 32*((b.L:ℝ)+1)*b.U*tauMax b.N*testCost p p.dual f.C / P
  have hb : a*((Y/(e:ℝ))^2+4*r*(Z/(e:ℝ))*(Y/(e:ℝ))) ≤ |a| *(Y^2+4*r*Z*Y) :=
    mul_le_mul (le_abs_self _) ha (by positivity) (abs_nonneg _)
  have hf₁ : 0 ≤ f.firstFactor b x V := Real.sqrt_nonneg _
  have hf₂ : 0 ≤ f.secondFactor b x := Real.sqrt_nonneg _
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  refine le_trans ?_ (show (f.firstFactor b x V *
    (Real.sqrt ((slice D e).card:ℝ)*Real.sqrt ((slice S e).card:ℝ)))^2 +
    (f.secondFactor b x * (slice D e).card)^2 ≤ _ by
      rw [add_sq]; linarith [show 0 ≤ f.firstFactor b x V *
        (Real.sqrt ((slice D e).card:ℝ)*Real.sqrt ((slice S e).card:ℝ)) *
        (f.secondFactor b x * (slice D e).card) by positivity])
  simp only [price,firstFactor,secondFactor,shrink,mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
  rw [Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
  apply le_trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hb (sq_nonneg _))) hf.le) hp)
  unfold a
  exact le_of_eq (by ring)

theorem summed (hx : 0 < x) (V : ℝ) {W : ℕ}
    (hs : ∀ l ∈ S, l.divisors.card ≤ W) :
    f.retainedPrice b x V ≤
      f.firstFactor b x V * Real.sqrt (((D.card:ℝ)*b.U)*(S.card*(W:ℝ))) +
      f.secondFactor b x * ((D.card:ℝ)*b.U) := by
  let E := goodDiv level D
  have hd (d : ℕ) (h : d ∈ D) := And.intro (b.hd d h).1 (b.hd d h).2.2.2
  let F := fun e => f.firstFactor b x V *
    (Real.sqrt ((slice D e).card:ℝ)*Real.sqrt ((slice S e).card:ℝ)) +
    f.secondFactor b x * (slice D e).card
  refine le_trans (b:=∑ e ∈ E.attach, F e.val)
    (sum_le_sum (fun e _ => f.block_charge b hx V (good_pos e.property))) ?_
  rw [sum_attach E F]
  unfold F
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (coupled_count D S E hd (fun l h => ⟨b.hs l h,hs l h⟩))
      (Real.sqrt_nonneg _))
    (mul_le_mul_of_nonneg_left (slice_total D E hd) (Real.sqrt_nonneg _))
end NewLevel
end MX19
