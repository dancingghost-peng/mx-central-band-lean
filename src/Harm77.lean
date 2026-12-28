import Mass77
open Finset Filter
noncomputable section
namespace MX77
open MX MX19 MX19.Estimate
open MX48 (tile low high Ax oriented Perm moduli bands band)
open MX55 (active55 size)
open MX72 (keep D Central)
open Real
open scoped FourierTransform Classical ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 20000
variable {H d X M N k j U p r t n m l u q v Y R Z w y z W : ℕ}
variable {e : Ax} {x : Four} {B : ℝ} {P Q : Finset ℕ}

open MX72 (err)
open MX53 (Room tau tn)
open MX73 (cost mods third inverse tau_one hitprice merged)
variable {V : Finset ℕ}

def table (H X t : ℕ) (B : ℝ) (w : ℕ) := ∑ e ∈ centralTags H B, |D H X t w e|

theorem nt (H X t : ℕ) (B : ℝ) (w : ℕ) : 0 ≤ table H X t B w :=
  sum_nonneg fun _ _ => abs_nonneg _

theorem carrier_le (a : Room H) (ht : t ≤ H/2) (B : ℝ)
    (g : ℕ → ℝ) (hg : ∀ n, 0 ≤ g n) :
    (∑ e ∈ centralTags H B, ∑ x ∈ keep H X t e, g x.prod) ≤
      MX53.B^3 * ∑ n ∈ Icc 1 H, g n := by
  have hz : ((centralTags H B):Set MX48.Ax).PairwiseDisjoint (active55 H t) := by
    intro i _ j _ hij
    apply disjoint_left.mpr
    intro x hi hj
    exact hij ((MX48.tile_key (mem_filter.mp hi).1).symm.trans (MX48.tile_key (mem_filter.mp hj).1))
  apply le_trans (b:=∑ x ∈ carrier H t B, g x.prod)
  · rw [carrier,sum_biUnion hz]
    exact sum_le_sum fun _ _ => sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun _ _ _ => hg _)
  let U := (carrier H t B).image Four.prod
  have hu : U ⊆ Icc 1 H := by
    intro n hn
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hn
    obtain ⟨e,he,hx⟩ := mem_biUnion.mp hx
    obtain ⟨hm,hl,hx⟩ := mem_filter.mp hx
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  have := MX53.bp
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg hu (fun n _ _ => hg n)) (by positivity : 0 ≤ MX53.B^3))
  rw [←sum_fiberwise_of_maps_to (s:=carrier H t B) (t:=U) (g:=Four.prod)
    (fun x hx => mem_image_of_mem _ hx),mul_sum]
  apply sum_le_sum
  intro n hn
  apply le_trans (b:=∑ _x ∈ (carrier H t B).filter (fun x => x.prod=n), g n)
  · exact le_of_eq (sum_congr rfl fun x h => congrArg g (mem_filter.mp h).2)
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (mult a ht hn) (hg n)

theorem total_price (a : Room H) (hx : H ≤ X) (hu : X < 2*H)
    (ht : t ≤ H/2) (B : ℝ) (hw : w ∈ Icc 1 H) :
    table H X t B w ≤ 4*MX53.B^3 * H * tau w / w := by
  apply le_trans (b:=∑ e ∈ centralTags H B, ∑ x ∈ keep H X t e, |residue X w x.prod|)
  · exact sum_le_sum fun e _ => abs_sum_le_sum_abs .. 
  apply (carrier_le (X:=X) a ht B (fun n => |residue X w n|) (fun _ => abs_nonneg _)).trans
  have hb := MX53.bp
  have hp : 0 < w := (mem_Icc.mp hw).1
  have he : 1 ≤ (H:ℝ)/w := (one_le_div (by positivity)).mpr (by exact_mod_cast (mem_Icc.mp hw).2)
  have htau := tau_one hp
  have hf := Nat.totient_pos.mpr hp
  apply le_trans (b:=MX53.B^3 * (2*H/(w:ℝ) + 1 + H*(tau w/w)))
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply le_trans (b:=∑ n ∈ Icc 1 H,
      ((if n%w = X%w then (1:ℝ) else 0)+1/(w.totient:ℝ)))
    · apply sum_le_sum
      intro n _
      unfold residue
      apply (abs_sub ..).trans
      apply add_le_add
      · exact (abs_of_nonneg (by split <;> norm_num)).le
      split <;> simp
    rw [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel]
    exact add_le_add (hitprice hx hu w) (mul_le_mul_of_nonneg_left (inverse hp) (by positivity))
  have hh : (H:ℝ)/w ≤ H*(tau w/w) := by
    rw [←mul_div_assoc]
    exact div_le_div_of_nonneg_right (le_mul_of_one_le_right (by positivity) htau) (by positivity)
  apply le_trans (b:=MX53.B^3*(4*((H:ℝ)*(tau w/w))))
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [mul_div_assoc];linarith
  exact le_of_eq (by ring)

theorem square_cost (a : Room H) (hx : H ≤ X) (hu : X < 2*H)
    (ht : t ≤ H/2) (B : ℝ) (hw : Q ⊆ Icc 1 H) :
    (∑ w ∈ Q, tau w^2 * table H X t B w) ≤ cost H := by
  have hb := MX53.bp
  apply le_trans _ (mul_le_mul_of_nonneg_left (third H) (by positivity : (0:ℝ) ≤ 4*MX53.B^3*H))
  rw [mul_sum]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg hw (fun w _ _ => by have := tn w;positivity))
  apply sum_le_sum
  intro w hm
  exact (mul_le_mul_of_nonneg_left (total_price a hx hu ht B (hw hm)) (sq_nonneg (tau w))).trans
    (le_of_eq (by ring))

theorem weighted (a : Room H) (hx : H ≤ X) (hu : X < 2*H)
    (ht : t ≤ H/2) (B : ℝ) (hw : Q ⊆ Icc 1 H) :
    (∑ w ∈ Q, tau w * table H X t B w)^2 ≤
      (∑ w ∈ Q, table H X t B w) * cost H := by
  let f := table H X t B
  have h := sum_mul_sq_le_sq_mul_sq Q (fun w => √(f w)) (fun w => tau w * √(f w))
  have hs (w : ℕ) : √(f w) ^ 2 = f w := Real.sq_sqrt (nt ..)
  have hn (w : ℕ) : √(f w) * (tau w*√(f w)) = tau w*f w := by
    rw [mul_left_comm,←sq,hs]
  simp only [hn,mul_pow,hs] at h
  exact h.trans (mul_le_mul_of_nonneg_left (square_cost a hx hu ht B hw)
    (sum_nonneg fun _ _ => nt ..))

def leftover (H X t : ℕ) (B : ℝ) (V P : Finset ℕ) (k : ℕ) :=
  ∑ e ∈ centralTags H B, ∑ v ∈ V, err H X t e P k v

theorem recover (a : Room H) (hx : H ≤ X) (hu : X < 2*H)
    (ht : t ≤ H/2) (B : ℝ) (hv : ∀ v ∈ V, 0 < v)
    (hp : ∀ p ∈ P, Nat.Prime p) (hw : mods V P k ⊆ Icc 1 H) :
    leftover H X t B V P k ≤ √((∑ w ∈ mods V P k, table H X t B w)*cost H) := by
  apply le_trans (b:=∑ w ∈ mods V P k, tau w * table H X t B w)
  · unfold leftover MX72.err table
    simp only [mul_sum]
    rw [sum_comm (s:=mods V P k)]
    exact sum_le_sum fun e _ => merged hv hp k (fun w => |D H X t w e|) (fun _ => abs_nonneg _)
  exact (le_abs_self _).trans ((Real.sqrt_sq_eq_abs _).symm.le.trans
    (Real.sqrt_le_sqrt (weighted a hx hu ht B hw)))


end MX77
