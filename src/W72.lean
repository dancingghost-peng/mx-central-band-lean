import Shape72
open Finset Filter
noncomputable section
namespace MX72
open MX MX19 MX19.Estimate MX19.Estimate.Spec
open MX48 (moduli bands band oriented Perm undo preserve invert tile low cut rough)
open MX55 (active55 tileSum highTile activeTags size routeB routeT routeW sorted55 perm55)
open MX71 (fits hasSingle)
open scoped FourierTransform Classical
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
variable {H d X q n k j c t : ℕ} {e : MX48.Ax} {x : Four}
open MX48 (lab moduli_gt)
open MX53 (Room room53)
open MX71 (cost scaled part)
open MX54 (LS PrimeSW)
open MX56 (outside_turn tile_turn tile_prefix)
variable {Q : Finset ℕ}

theorem sharp (a : Room H) (sw : MX54.PrimeSW H) (ht : t ≤ H/2)
    (hq : 0 < q) (hu : q ≤ H) (hx : X.Coprime q) :
    ‖-(1:ℂ)/4 * highTile H t X q e‖ ≤ |scaled H X t q e| + (1/4)*(size H 196 / q.totient) := by
  have h := MX55.tile_diff (e:=e) sw a (by omega : t ≤ H) hq hu hx
  have he : ‖(-(1:ℂ)/4 * (tileSum H X t q e:ℂ))‖ = |scaled H X t q e| := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,scaled,abs_mul]
    norm_num
  rw [← he,←sub_le_iff_le_add']
  apply (norm_sub_norm_le ..).trans
  rw [←mul_sub,norm_mul,norm_sub_rev]
  rw [show ‖-(1:ℂ)/4‖=(1:ℝ)/4 by norm_num]
  exact mul_le_mul_of_nonneg_left h (by norm_num)

theorem promote (a : Room H) (sw : PrimeSW H) (ht : t ≤ H/2) (hq : Q ⊆ Icc 1 H)
    (hu : ∀ q ∈ Q, X.Coprime q)
    (h : ∑ q ∈ Q, |scaled H X t q e| ≤ (2+43*MX53.B^3)*size H 18) :
    (∑ q ∈ Q, ‖-(1:ℂ)/4 * highTile H t X q e‖) ≤ cost * size H 18 := by
  have hl := a.pos
  apply le_trans (b:=∑ q ∈ Q, (|scaled H X t q e| + 1/4*(size H 196/q.totient)))
  · exact sum_le_sum fun q hm =>
      sharp a sw ht (mem_Icc.mp (hq hm)).1 (mem_Icc.mp (hq hm)).2 (hu q hm)
  rw [sum_add_distrib,←mul_sum]
  apply (add_le_add h (mul_le_mul_of_nonneg_left (MX71.low_cost a hq)
    (by norm_num : (0:ℝ) ≤ 1/4))).trans
  have h0 : 0 ≤ size H 18 := by unfold size;positivity
  unfold cost
  linarith

theorem W72 (w : Weil42) (ls : LS) (sw0 : MX69.SiegelWalfisz) (b : ℝ) :
    ∀ᶠ H : ℕ in atTop, ∀ {X t d : ℕ}, H ≤ X → X < 2*H → t ≤ H/2 →
      d ∈ bands (moduli H X b) → ∀ e ∈ MX56.picked H,
    (∑ q ∈ band (moduli H X b) d, ‖-(1:ℂ)/4 * highTile H t X q e‖) ≤ cost * size H 18 := by
  filter_upwards [MX56.environments w b,room53,MX54.exclude (MX69.old_intervals sw0),
    MX56.uniform,MX56.tinyDiv,MX50.log_le] with H env a sw hu hs hw'
  intro X t d hx hX ht hd e hem
  have hw := hw'.1
  apply promote a sw ht ((filter_subset ..).trans (MX55.small_moduli H X b))
    (fun _ h => (mem_filter.mp (mem_filter.mp h).1).2.2.1)
  · obtain ⟨ha,perm,hg⟩ := mem_filter.mp hem
    have he' := outside_turn (mem_filter.mp (mem_filter.mp ha).1).2 perm
    let j := Encodable.encode (oriented e perm)
    let fn (q : ℕ) := |prefixSum (modelError (R4 ((lab H j).actual hw)) X q) t|
    apply le_trans (b:=∑ q ∈ band (moduli H X b) d, fn q)
    · exact le_of_eq (sum_congr rfl fun q _ => by unfold fn j scaled;rw [tile_turn H X t q e perm,tile_prefix hw he' ht])
    have htp : t < X := by have := a.big;omega
    have cop : ∀ q ∈ band (moduli H X b) d, 1 < q ∧ X.Coprime q := by
      intro q hq
      have h := (mem_filter.mp hq).1
      exact ⟨moduli_gt H X b q h,(mem_filter.mp h).2.2.1⟩
    exact ((MX49.plan H j hw X 400 (moduli_gt H X b) d).bound ht htp cop).trans
      (MX56.amount_bound ls sw (env X hx hX j hg d hd) hs hu hw b ht)

end MX72
