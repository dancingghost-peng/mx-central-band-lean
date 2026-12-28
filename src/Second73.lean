import Expand73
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

def chan (M X d p r : ℕ) (u : ℕ × ℕ) : ℂ :=
  if u.1.Coprime p ∧ u.2.Coprime r then delta M d p r (rep X d p r u.1 u.2) else 0
def bundle (M X d : ℕ) (P : Finset ℕ) (z : ℕ → ℕ → ℂ) (u : ℕ × ℕ) :=
  ∑ p ∈ P, ∑ r ∈ P.erase p, z p r * chan M X d p r u
def energy (M N X d : ℕ) (P : Finset ℕ) (z : ℕ → ℕ → ℂ) :=
  ∑ u ∈ meet (Icc 1 (2*N)) d, ‖bundle M X d P z u‖^2

def units (H d : ℕ) (P : Finset ℕ) :=
  ∀ p ∈ P, Nat.Prime p ∧ (p:ℝ) ≤ cut H ∧ ¬p ∣ d

theorem channel (b : Block H M N A) (hd : 0 < d) (hx : X.Coprime d)
    (hp : units H d P) (h1 : p ∈ P) (h2 : r ∈ P.erase p) (α : ℕ → ℂ) :
    form M (F A α X d p) (F A α X d r) =
      ∑ u ∈ meet A d, α u.1 * conj (α u.2) * chan M X d p r u := by
  obtain ⟨hne,hr⟩ := mem_erase.mp h2
  obtain ⟨pp,ps,_⟩ := hp p h1
  obtain ⟨rp,rs,rd⟩ := hp r hr
  have ha : (d*p).Coprime r := by
    apply Nat.Coprime.symm
    apply rp.coprime_iff_not_dvd.mpr
    intro hh
    exact (rp.dvd_mul.mp hh).elim rd (fun e => hne ((Nat.prime_dvd_prime_iff_eq rp pp).mp e))
  have h1' := fun (n : ℕ) (hn : n ∈ A) => short_cp b pp ps hn
  have h2' := fun (n : ℕ) (hn : n ∈ A) => short_cp b rp rs hn
  rw [common_wave hd hx pp.pos rp.pos ha h1' h2']
  apply sum_congr rfl
  intro u hu
  obtain ⟨hi,hj⟩ := mem_product.mp (mem_filter.mp hu).1
  rw [chan,if_pos ⟨h1' _ hi,h2' _ hj⟩]

theorem phase_pair (b : Block H M N A) (hd : 0 < d) (hx : X.Coprime d)
    (hp : units H d P) (α : ℕ → ℂ) :
    ∃ z : ℕ → ℕ → ℂ, (∀ p r, ‖z p r‖ ≤ 1) ∧
      off M P A α X d = ‖∑ u ∈ meet A d, α u.1 * conj (α u.2) * bundle M X d P z u‖ := by
  let L := fun p r => form M (F A α X d p) (F A α X d r)
  let z := fun p r => phase (L p r)
  refine ⟨z,fun p r => phase_norm _,?_⟩
  let g := fun (u : ℕ × ℕ) p r => α u.1 * conj (α u.2) * (z p r * chan M X d p r u)
  have he : (∑ u ∈ meet A d, α u.1 * conj (α u.2) * bundle M X d P z u) =
      (off M P A α X d : ℂ) := by
    simp only [bundle,mul_sum,off,Complex.ofReal_sum]
    change (∑ u ∈ meet A d, ∑ p ∈ P, ∑ r ∈ P.erase p, g u p r) = _
    rw [sum_comm]
    apply sum_congr rfl
    intro p h1
    rw [sum_comm]
    apply sum_congr rfl
    intro r h2
    rw [←phase_mul]
    change _ = z p r * form M (F A α X d p) (F A α X d r)
    rw [channel b hd hx hp h1 h2,mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm ..
  rw [he,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg]
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => norm_nonneg _

end Shift
end MX73
