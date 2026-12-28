import Eis24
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

variable {M P r X s : ℕ} {D S : Finset ℕ} {Y Z V : ℝ} {w : ℕ → ℂ}
def eRight (q : ℕ) (V : ℝ) (l : ℕ) := V*(Real.sqrt (l.gcd q:ℝ) / Real.sqrt q)

theorem continuous_fee (hp : 0 < P) (hs : 0 < s) (hy : 0 < Y) (hv : 0 ≤ V)
    (hl : ∀ l ∈ S, 0 < l ∧ (l:ℝ) ≤ 2*Y)
    (hw : ∀ l ∈ S, ‖w l‖ ≤ 1)
    (short : (D.card:ℝ)*(2*Y) ≤ (P:ℝ)^2) :
    ((∑ _d ∈ D, V*(1/Real.sqrt P)) * ∑ l ∈ S, ‖w l‖ * eRight (s*P) V l)
      ≤ (V^2*(s*P).divisors.card) * eight D X P r Y Z := by
  have hq := Nat.mul_pos hs hp
  have hr : ∑ l ∈ S, ‖w l‖ * eRight (s*P) V l ≤
      V * (2*Y * (s*P).divisors.card / Real.sqrt P) := by
    apply le_trans (b:=∑ l ∈ S, V*(Real.sqrt (l.gcd (s*P):ℝ)/Real.sqrt P))
    · apply sum_le_sum
      intro l h
      have ht : (P:ℝ) ≤ (s*P:ℕ) := by exact_mod_cast Nat.le_mul_of_pos_left P hs
      unfold eRight
      apply (mul_le_of_le_one_left (by positivity) (hw l h)).trans
      gcongr
    rw [← mul_sum,← sum_div]
    have hu := eis_right S hq ⌊2*Y⌋₊ (fun l h => ⟨(hl _ h).1,Nat.le_floor (hl _ h).2⟩)
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (hu.trans (mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) (by positivity)))
      (by positivity)) hv
  rw [sum_const,nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_left hr (by positivity)).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (base_le D X P r hy.le) (by positivity))
  have ht : (D.card:ℝ)*(2*Y) / P ≤ base D Y := by
    have hh : base D Y ≤ (P:ℝ) := (Real.sqrt_le_left (by positivity)).mpr short
    rw [div_le_iff₀ (by positivity)]
    calc
      _ = base D Y * base D Y := (Real.mul_self_sqrt (by positivity)).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hh (Real.sqrt_nonneg _)
  apply le_trans _ (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ V^2*(s*P).divisors.card))
  apply le_of_eq
  field_simp
  rw [Real.sq_sqrt (by positivity)]

def eCost (D S : Finset ℕ) (P s : ℕ) (w : ℕ → ℂ) (B V : ℝ) :=
  (∑ _d ∈ D, B*(V*(1/Real.sqrt P))) * ∑ l ∈ S, ‖w l‖ * eRight (s*P) V l

theorem eis_branch {C B : ℝ} {u : ℕ → ℂ} {h : ℂ} (v : ℕ → ℂ)
    (E : Eisenstein M (s*P) C u) (hx : 0 < X) (hp : 0 < P) (hs : 0 < s)
    (hd : ∀ d ∈ D, 0 < d ∧ P.Coprime (X*d))
    (hl : ∀ l ∈ S, 0 < l) (hm : 0 < M) (hm' : M ∣ s*P)
    (hh : ‖h‖ ≤ B) (hC : 0 ≤ C)
    (td : ∀ d ∈ D, C*M.divisors.card*(X*d).divisors.card ≤ V)
    (tl : ∀ l ∈ S, C*M.divisors.card*l.divisors.card ≤ V) :
    Branch X D S v w (eisMat (fun n => h*u n) u) (eCost D S P s w B V) := by
  apply Branch.eis
  · intro d hd'
    have h₀ := eis_point E (Nat.mul_pos hx (hd _ hd').1) hm (Nat.mul_pos hs hp) hm'
    have hV : 0 ≤ V := le_trans (by positivity) (td _ hd')
    rw [norm_mul]
    exact mul_le_mul hh (h₀.trans (mul_le_mul (td _ hd') (eis_left (hd _ hd').2 hp hs)
      (by positivity) hV)) (norm_nonneg _) ((norm_nonneg _).trans hh)
  · intro l hl'
    exact (eis_point E (hl _ hl') hm (Nat.mul_pos hs hp) hm').trans
      (mul_le_mul_of_nonneg_right (tl _ hl') (by positivity))

end Estimate
end MX19
