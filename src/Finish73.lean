import Second73
open Finset Filter
noncomputable section
namespace MX73
open MX MX19 MX19.Estimate 
open MX48 (moduli bands band oriented Perm undo preserve invert tile low cut rough)
open MX55 (active55 tileSum highTile activeTags size routeB routeT routeW sorted55 perm55)
open MX71 (fits hasSingle)
open scoped FourierTransform Classical
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
variable {H d X q n k j c t : ℕ} {e : MX48.Ax} {x : Four}

open MX72 (keep D centralTags pack okP err)
open MX53 (Room tau tn)
open Real
variable {P V Q : Finset ℕ} {v w : ℕ} {B : ℝ}

namespace Shift
variable {A : Finset ℕ} {M N p r : ℕ}


open scoped ComplexConjugate
variable {α β : ℕ → ℂ}

theorem second (b : Block H M N A) (hd : 0 < d) (hn : d ≤ N)
    (hx : X.Coprime d) (hp : units H d P) (ha : ∀ n ∈ A, ‖α n‖ ≤ 1) :
    ∃ z : ℕ → ℕ → ℂ, (∀ p r, ‖z p r‖ ≤ 1) ∧
      off M P A α X d ^ 2 ≤ (6*N^2/(d:ℝ)) * energy M N X d P z := by
  obtain ⟨z,hz,he⟩ := phase_pair b hd hx hp α
  refine ⟨z,hz,?_⟩
  rw [he]
  let g := fun (u : ℕ × ℕ) => α u.1 * conj (α u.2)
  let f := bundle M X d P z
  have hc : (∑ u ∈ meet A d, ‖g u‖^2) ≤ 6*N^2/(d:ℝ) := by
    apply le_trans _ (support b hd hn)
    apply le_trans (b:=∑ _u ∈ meet A d, (1:ℝ))
    · apply sum_le_sum
      intro u hu
      obtain ⟨hi,hj⟩ := mem_product.mp (mem_filter.mp hu).1
      have hg : ‖g u‖ ≤ 1 := by
        unfold g
        rw [norm_mul,RCLike.norm_conj]
        exact mul_le_one₀ (ha _ hi) (norm_nonneg _) (ha _ hj)
      simpa using pow_le_pow_left₀ (norm_nonneg _) hg 2
    simp
  have hs : meet A d ⊆ meet (Icc 1 (2*N)) d := by
    intro u hu
    obtain ⟨hu,hv⟩ := mem_filter.mp hu
    exact mem_filter.mpr ⟨product_subset_product b.size b.size hu,hv⟩
  have hf : (∑ u ∈ meet A d, ‖f u‖^2) ≤ energy M N X d P z :=
    sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => sq_nonneg _
  have ht := sum_mul_sq_le_sq_mul_sq (meet A d) (fun u => ‖g u‖) (fun u => ‖f u‖)
  apply le_trans _ (mul_le_mul hc hf (sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
  apply le_trans _ ht
  simp_rw [←norm_mul]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le ..) _

theorem lift73 (a : Room H) (b : Block H M N A) (hd : 0 < d) (hn : d ≤ N)
    (hr : 0 < r) (hl : d*(2*r) ≤ M*N) (hp : P ⊆ Icc r (2*r))
    (hx : ∀ p ∈ P, X.Coprime (d*p)) (hc : X.Coprime d) (hu : units H d P)
    (ha : ∀ n ∈ A, ‖α n‖ ≤ 1) (hb : ∀ m ∈ Icc M (2*M), ‖β m‖ ≤ 1) :
    ∃ z : ℕ → ℕ → ℂ, (∀ p r, ‖z p r‖ ≤ 1) ∧
      (∑ p ∈ P, ‖term M A α β X d p‖)^2 ≤
      2*(M*(28*MX53.B*T M N d*(5/(r:ℝ)+d/(N:ℝ))) +
        √((6*N^2/(d:ℝ))*energy M N X d P z)) := by
  obtain ⟨z,hz,hs⟩ := second b hd hn hc hu ha
  refine ⟨z,hz,(first_bill a b hd hn hr hl hp hx ha hb).trans ?_⟩
  exact mul_le_mul_of_nonneg_left (add_le_add_right
    (le_trans (le_abs_self _) (by rw [←Real.sqrt_sq_eq_abs];exact Real.sqrt_le_sqrt hs)) _) (by norm_num)
end Shift
end MX73
