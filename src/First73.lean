import Triangle73
import Tariff73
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

def cTri (M : ℕ) (f : ℕ → ℂ) :=
  ∑ i ∈ range M, ∑ j ∈ range (2*M), f (1+i+j)

theorem sum_tri {ι : Type} (M : ℕ) (s : Finset ι) (f : ι → ℕ → ℂ) :
    cTri M (fun m => ∑ i ∈ s, f i m) = ∑ i ∈ s, cTri M (f i) := by
  unfold cTri
  simp_rw [sum_comm (s:=range (2*M)) (t:=s)]
  rw [sum_comm]

theorem mul_tri (M : ℕ) (c : ℂ) (f : ℕ → ℂ) :
    cTri M (fun m => c*f m) = c*cTri M f := by
  simp only [cTri,mul_sum]

def phase (z : ℂ) := conj z / (‖z‖:ℂ)
theorem phase_norm (z : ℂ) : ‖phase z‖ ≤ 1 := by
  rw [phase,norm_div,RCLike.norm_conj,Complex.norm_real,Real.norm_eq_abs,abs_norm]
  exact div_self_le_one _
theorem phase_mul (z : ℂ) : phase z * z = (‖z‖:ℂ) := by
  by_cases h : z=0
  · simp [h]
  rw [phase,div_mul_eq_mul_div,mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq,
    Complex.ofReal_pow,sq,mul_div_cancel_right₀ _ (by exact_mod_cast (norm_ne_zero_iff.mpr h))]

def raw (M : ℕ) (A : Finset ℕ) (α β : ℕ → ℂ) (X w : ℕ) :=
  ∑ m ∈ Icc M (2*M), β m * line A α X m w
def term (M : ℕ) (A : Finset ℕ) (α β : ℕ → ℂ) (X d p : ℕ) :=
  raw M A α β X (d*p) - raw M A α β X d/(p:ℂ)

theorem term_eq (M : ℕ) (A : Finset ℕ) (α β : ℕ → ℂ) (X d p : ℕ) :
    term M A α β X d p = ∑ m ∈ Icc M (2*M), β m * F A α X d p m := by
  simp only [term,raw,F,sum_div,mul_sub,←mul_div_assoc,sum_sub_distrib]

theorem select (M : ℕ) (A : Finset ℕ) (α β : ℕ → ℂ) (X d : ℕ) (P : Finset ℕ) :
    ∃ z : ℕ → ℂ, (∀ p, ‖z p‖ ≤ 1) ∧
      (∑ p ∈ P, ‖term M A α β X d p‖) =
        ‖∑ m ∈ Icc M (2*M), β m * ∑ p ∈ P, z p * F A α X d p m‖ := by
  let t := term M A α β X d
  let z := fun p => phase (t p)
  refine ⟨z,fun p => phase_norm _,?_⟩
  have he : (∑ m ∈ Icc M (2*M), β m * ∑ p ∈ P, z p * F A α X d p m) =
      ((∑ p ∈ P, ‖t p‖:ℝ):ℂ) := by
    simp only [mul_sum]
    rw [sum_comm,Complex.ofReal_sum]
    apply sum_congr rfl
    intro p _
    rw [← phase_mul (t p)]
    change _ = z p * term M A α β X d p
    rw [term_eq,mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm .. 
  rw [he,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sum_nonneg fun _ _ => norm_nonneg _)]

theorem first (hM : 0 < M) (hb : ∀ m ∈ Icc M (2*M), ‖β m‖ ≤ 1) (f : ℕ → ℂ) :
    ‖∑ m ∈ Icc M (2*M), β m*f m‖^2 ≤ 2*tri M (fun m => ‖f m‖^2) := by
  let U := Icc M (2*M)
  have h := sum_mul_sq_le_sq_mul_sq U (fun m => ‖β m‖) (fun m => ‖f m‖)
  have hc : (∑ m ∈ U, ‖β m‖^2) ≤ 2*(M:ℝ) := by
    apply le_trans (b:=∑ _m ∈ U, (1:ℝ))
    · apply sum_le_sum
      intro m hm
      simpa using pow_le_pow_left₀ (norm_nonneg _) (hb m hm) 2
    rw [sum_const,nsmul_eq_mul,mul_one,Nat.card_Icc]
    exact_mod_cast (show 2*M+1-M ≤ 2*M by omega)
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (sandwich (fun m => ‖f m‖^2) (fun _ => sq_nonneg _) M).1 (by norm_num : (0:ℝ) ≤ 2))
  rw [←mul_assoc]
  apply le_trans _ (mul_le_mul_of_nonneg_right hc (sum_nonneg fun _ _ => sq_nonneg _))
  apply le_trans _ h
  simp_rw [←norm_mul]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le ..) _
end Shift
end MX73
