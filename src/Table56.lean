import Tags56
import Cell56
open Finset Filter
noncomputable section
namespace MX56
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
variable {e : Ax} {b : ℝ} {t : ℕ}
theorem environments (w : Weil42) (b : ℝ) :
    ∀ᶠ H : ℕ in atTop, ∀ X, H ≤ X → X < 2*H → ∀ i, Good H i → ∀ d ∈ bands (moduli H X b), Context H i d X := by
  have hic : ∀ᶠ H in atTop, Can H := interpolation
  filter_upwards [room53,MX49.small b,hic,MX50.divs,MX54.regular,MX52.tight_eventually,
    MX52A.prep (le_refl MX52.order)] with H a hsm hc hs hr ht hp
  intro X hx hX i hi d hd'
  have hm : ∀ q ∈ moduli H X b, Thin H b q := fun _ h => (mem_filter.mp h).2.1
  obtain ⟨f⟩ := MX56.frame hsm hm (moduli_gt H X b) hi hd'
  exact ⟨a,⟨f⟩,hi,hx,hX,hs,hr,ht,hc,w,hp⟩

def wSum (H X t : ℕ) (b : ℝ) := ∑ e ∈ picked H, ∑ q ∈ moduli H X b, |-(1:ℝ)/4 * tileSum H X t q e|
theorem w_table (ls : LS) (p : PrimeIntervals) (w : Weil42) (b : ℝ) :
    ∀ᶠ H : ℕ in atTop, ∀ X, H ≤ X → X < 2*H → ∀ t, t ≤ H/2 →
      wSum H X t b ≤ constant*size H 8 := by
  have he : ∀ᶠ H in atTop, PrimeSW H := exclude p
  filter_upwards [environments w b,room53,he,MX56.uniform,tinyDiv,MX50.log_le] with H env a sw hu hs hw'
  intro X hx hX t ht
  have hl := a.pos
  have hw := hw'.1
  have hc := constant_pos
  let B := bands (moduli H X b)
  have hrow (e : Ax) (hem : e ∈ picked H) :
      ∑ q ∈ moduli H X b, |-(1:ℝ)/4 * tileSum H X t q e| ≤
        ∑ _d ∈ B, constant*size H 18 := by
    obtain ⟨ha,perm,hg⟩ := mem_filter.mp hem
    have he' := outside_turn (mem_filter.mp (mem_filter.mp ha).1).2 perm
    let j := Encodable.encode (oriented e perm)
    let fn (q : ℕ) := |prefixSum (modelError (R4 ((lab H j).actual hw)) X q) t|
    apply le_trans (b:=∑ q ∈ moduli H X b, fn q)
    · exact le_of_eq (sum_congr rfl fun q _ => by unfold fn j;rw [tile_turn H X t q e perm,tile_prefix hw he' ht])
    rw [←bands_eq (moduli H X b),sum_biUnion (bands_dis _)]
    apply sum_le_sum
    intro d hd
    have htp : t < X := by have := a.big;omega
    have cop : ∀ q ∈ band (moduli H X b) d, 1 < q ∧ X.Coprime q := by
      intro q hq
      have h := (mem_filter.mp hq).1
      exact ⟨moduli_gt H X b q h,(mem_filter.mp h).2.2.1⟩
    exact ((MX49.plan H j hw X 400 (moduli_gt H X b) d).bound ht htp cop).trans
      (amount_bound ls sw (env X hx hX j hg d hd) hs hu hw b ht)
  unfold wSum
  apply (sum_le_sum hrow).trans
  simp only [sum_const,nsmul_eq_mul]
  have hcounts : ((picked H).card:ℝ) ≤ (logScale H)^8 := by
    unfold picked
    exact (Nat.cast_le.mpr (card_filter_le ..)).trans (tag_bound a)
  apply (mul_le_mul hcounts (mul_le_mul_of_nonneg_right ((counts a).2 X b)
    (by unfold size; positivity : 0 ≤ constant*size H 18)) (by unfold size;positivity) (by positivity)).trans
  unfold size
  exact le_of_eq (by field_simp)

end MX56
