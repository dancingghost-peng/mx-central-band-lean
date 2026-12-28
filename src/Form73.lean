import First73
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
variable {α β z : ℕ → ℂ}

def form (M : ℕ) (f g : ℕ → ℂ) :=
  cTri M (fun m => f m*conj (g m))

theorem self_form (M : ℕ) (f : ℕ → ℂ) :
    form M f f = (tri M fun m => ‖f m‖^2 : ℝ) := by
  simp only [form,cTri,tri,Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.ofReal_sum]

theorem decompose (M : ℕ) (P : Finset ℕ) (z : ℕ → ℂ) (F : ℕ → ℕ → ℂ) :
    form M (fun m => ∑ p ∈ P, z p * F p m) (fun m => ∑ p ∈ P, z p * F p m) =
      ∑ p ∈ P, ∑ r ∈ P, z p * conj (z r) * form M (F p) (F r) := by
  unfold form
  simp only [map_sum,map_mul,sum_mul]
  simp only [mul_sum]
  rw [sum_tri M P (fun p m => ∑ r ∈ P, z p * F p m * (conj (z r) * conj (F r m)))]
  apply sum_congr rfl
  intro p _
  rw [sum_tri M P (fun r m => z p * F p m * (conj (z r) * conj (F r m)))]
  apply sum_congr rfl
  intro r _
  rw [←mul_tri]
  congr 1;funext m;ring

theorem diagonal (M : ℕ) (A : Finset ℕ) (α : ℕ → ℂ) (X d p : ℕ) :
    ‖form M (F A α X d p) (F A α X d p)‖ ≤ M * diag M A α X d p := by
  rw [self_form,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg]
  · exact (sandwich _ (fun _ => sq_nonneg _) M).2
  exact sum_nonneg (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)

def off (M : ℕ) (P A : Finset ℕ) (α : ℕ → ℂ) (X d : ℕ) :=
   ∑ p ∈ P, ∑ r ∈ P.erase p, ‖form M (F A α X d p) (F A α X d r)‖

theorem expand (M : ℕ) (P A : Finset ℕ) (α : ℕ → ℂ) (X d : ℕ) (hz : ∀ p, ‖z p‖ ≤ 1) :
    tri M (fun m => ‖∑ p ∈ P, z p * F A α X d p m‖^2) ≤
      (M:ℝ)*(∑ p ∈ P, diag M A α X d p) + off M P A α X d := by
  let g := F A α X d
  apply le_trans (b:=‖form M (fun m => ∑ p ∈ P, z p * g p m)
      (fun m => ∑ p ∈ P, z p * g p m)‖)
  · rw [self_form,Complex.norm_real,Real.norm_eq_abs]; exact le_abs_self _
  rw [decompose,off,mul_sum,←sum_add_distrib]
  apply (norm_sum_le ..).trans
  apply sum_le_sum
  intro p hp
  apply le_trans (b:=∑ r ∈ P, ‖form M (g p) (g r)‖)
  · apply (norm_sum_le ..).trans
    apply sum_le_sum
    intro r _
    rw [norm_mul,norm_mul,RCLike.norm_conj]
    exact mul_le_of_le_one_left (norm_nonneg _) (mul_le_one₀ (hz p) (norm_nonneg _) (hz r))
  rw [←add_sum_erase _ _ hp]
  exact add_le_add_left (diagonal M A α X d p) _

theorem first_bill (a : Room H) (b : Block H M N A) (hd : 0 < d) (hn : d ≤ N)
    (hr : 0 < r) (hl : d*(2*r) ≤ M*N) (hp : P ⊆ Icc r (2*r))
    (hx : ∀ p ∈ P, X.Coprime (d*p)) (ha : ∀ n ∈ A, ‖α n‖ ≤ 1)
    (hb : ∀ m ∈ Icc M (2*M), ‖β m‖ ≤ 1) :
    (∑ p ∈ P, ‖term M A α β X d p‖)^2 ≤
      2*(M*(28*MX53.B*T M N d*(5/(r:ℝ)+d/(N:ℝ))) + off M P A α X d) := by
  obtain ⟨z,hz,he⟩ := select M A α β X d P
  rw [he]
  apply (first b.m hb _).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply (expand M P A α X d hz).trans
  exact add_le_add_left (mul_le_mul_of_nonneg_left (invoice a b hd hn hr hl hp hx ha)
    (by positivity)) _
end Shift
end MX73
