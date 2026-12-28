import CostB72
import SquareB72
open Finset Filter
noncomputable section
namespace MXB72
open MX MX18 MX19 MX19.Estimate MX48 MX49 MX50
open scoped FourierTransform ContDiff Classical
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 22000
open Real

open MX19.Estimate.Spec
variable {H W X i d R : ℕ} {hw : 0 < W} {κ : Key} {Q : Finset ℕ} {hq : ∀ q ∈ Q, 1 < q}
variable {j v U D : ℕ} {r : ℤ}

open MX53 MX54 MX55

theorem all_cell (ls : LS) (sw : PrimeSW H) (c : Context H i d X)
    (hs : TinyDiv H) (hu : Uniform H) (hw : 0 < W) (κ : Key) (hq : ∀ q ∈ Q, 1 < q) :
    chargeWindow (M H i).test X ((MX49.plan H i hw X 400 hq d).a κ) ≤ 4 * nearCap H i d := by
  obtain ⟨f⟩ := c.geom
  have hp := pair_bill ls sw c hw κ hq
  have hn := (paired_le f c.hi hw κ hq (radius H i d 400)).trans (fee_le f c.ok le_rfl le_rfl)
  have hr := second_root c.weil f hs c.divs hu c.prep c.ok c.lo c.hi hw κ hq 400
  apply (add_le_add hp (add_le_add hn hr)).trans
  exact le_of_eq (by ring)

theorem whole_cell (ls : LS) (sw : PrimeSW H) (c : Context H i d X)
    (hs : TinyDiv H) (hu : Uniform H) (hw : 0 < width H) (hq : ∀ q ∈ Q, 1 < q) (t : ℕ) :
    (MX49.plan H i hw X 400 hq d).amount t ≤ 2*size H 30 + amount54 H i hw X hq d t := by
  obtain ⟨f⟩ := c.geom
  let a := c.ok
  have hl := a.pos
  have hcap : √((logScale H)^161*((logScale H)^161*(2*(Qs d).n*((M H i).n*logScale H))*
      (4*nearCap H i d))) ≤ 2*size H 30 := by
    rw [show (logScale H)^161*((logScale H)^161*(2*(Qs d).n*((M H i).n*logScale H))*
      (4*nearCap H i d)) = 2^2*((logScale H)^161*((logScale H)^161*
        (2*(Qs d).n*((M H i).n*logScale H))*nearCap H i d)) by ring,
      Real.sqrt_mul (by norm_num),Real.sqrt_sq (by norm_num)]
    exact mul_le_mul_of_nonneg_left (MX53.algebra a.oneL (Nat.cast_nonneg _)
      (by exact_mod_cast (Qs d).pos) (by exact_mod_cast MXB72.volume f) (by linarith [c.ok.large]))
      (by norm_num)
  rw [amount_eq,Plan.amount,←add_assoc]
  apply add_le_add_left
  apply add_le_add_left
  apply le_trans _ hcap
  apply Real.sqrt_le_sqrt
  · let g := ((lab H i).grid hw).prune X
    let A := (g.labels.card:ℝ)*(2*(width H:ℝ))^4
    let G := g.good (Labels.lower H) t
    let p := MX49.plan H i hw X 400 hq d
    have ha : A ≤ (logScale H)^161 := by
      change (({i} : Finset ℕ).card:ℝ)*(2*width H)^4 ≤ _
      rw [card_singleton,Nat.cast_one,one_mul]
      exact fine a
    have step := discretize (S:=G) (B:=A) (D:=(logScale H)^161)
      (a:=fun k => ((band Q d).card:ℝ)*beta2 (g.cell k))
      (g:=fun k => chargeWindow (M H i).test X (p.a k)) (h:=fun _ => 0)
      (C:=2*(Qs d).n*((M H i).n*logScale H)) (E:=4*nearCap H i d)
      (by unfold A;positivity) (by positivity) (by unfold nearCap MX50.rate; positivity)
      ha (fine_count a hw X i t).2 (by
        intro k _
        refine ⟨by unfold beta2;positivity,?_⟩
        apply mul_le_mul (q_count Q d) _ (by unfold beta2;positivity) (by positivity)
        apply (MXB72.beta f hw X k).trans
        rw [mul_comm 5,mul_assoc]
        exact mul_le_mul_of_nonneg_left a.mul (Nat.cast_nonneg _))
      (fun k _ => (all_cell ls sw c hs hu hw k hq).trans (le_add_of_nonneg_left le_rfl))
    simp only [mul_zero,zero_div,sum_const_zero,zero_add] at step
    exact step

def constant : ℝ := 2+43*MX53.B^3
theorem constant_pos : 0 < constant := by have := MX53.bp; unfold constant;positivity
theorem amount_bound (ls : LS) (sw : PrimeSW H) (c : Context H i d X)
    (hs : TinyDiv H) (hu : Uniform H) (hw : 0 < width H) (b : ℝ)
    {t : ℕ} (ht : t ≤ H/2) :
    (MX49.plan H i hw X 400 (moduli_gt H X b) d).amount t ≤ constant*size H 18 := by
  apply (whole_cell ls sw c hs hu hw (moduli_gt H X b) t).trans
  rw [amount_eq]
  have sub : band (moduli H X b) d ⊆ Icc 1 H := fun _ h => small_moduli H X b (mem_filter.mp h).1
  have hsize : size H 30 ≤ size H 18 := by
    unfold size
    exact div_le_div_of_nonneg_left (by positivity) (pow_pos c.ok.pos _)
      (pow_le_pow_right₀ c.ok.oneL (by decide))
  apply (add_le_add (mul_le_mul_of_nonneg_left hsize (by norm_num : (0:ℝ) ≤ 2))
    (add_le_add (endpoint c.ok c.idx hw c.lo c.hi ht sub)
      (pruning (hw:=hw) c.ok c.divs c.idx c.lo c.hi ht sub))).trans
  unfold constant
  exact le_of_eq (by ring)

end MXB72

