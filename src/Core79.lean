import Envelope78
open Finset Filter
noncomputable section
namespace MX79
open MX Real
open MX53 (tau tn)
open MX76 (U Env slack76 environs)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 20000
variable {H X M N m n p q r g t a b l u i j d : ℕ}
variable {P Q S : Finset ℕ} {G A B : ℝ} {c f : ℕ → ℝ}

def ell (X : ℕ) := 1 + log X
theorem ell_one (X : ℕ) : 1 ≤ ell X := by
  by_cases hx : X = 0
  · simp [ell,hx]
  exact le_add_of_nonneg_right (log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hx))

structure Window (H X M N : ℕ) (P Q : Finset ℕ) : Prop where
  side : M*N ≤ H
  low : 0<N
  ps : P ⊆ Icc N (2*N)
  qs : Q ⊆ Icc 1 X
  cp : ∀ q ∈ Q, X.Coprime q
  fit : ∀ p ∈ P, M*p < X

theorem Window.point (w : Window H X M N P Q) (hm : m ∈ Icc 1 M) (hp : p ∈ P) :
    m*p ∈ Ico 1 X := by
  obtain ⟨hl,hu⟩ := mem_Icc.mp hm
  have ha := (mem_Icc.mp (w.ps hp)).1
  exact mem_Ico.mpr ⟨Nat.mul_pos hl (w.low.trans_le ha),
    (Nat.mul_le_mul_right _ hu).trans_lt (w.fit p hp)⟩

theorem Window.num (w : Window H X M N P Q) : (P.card:ℝ) ≤ 2*N := by
  have h : P ⊆ Icc 1 (2*N) := fun p hp => mem_Icc.mpr
    ⟨w.low.trans_le (mem_Icc.mp (w.ps hp)).1,(mem_Icc.mp (w.ps hp)).2⟩
  have hh := card_le_card h
  rw [Nat.card_Icc,Nat.add_sub_cancel] at hh
  exact_mod_cast hh

def cap (X N m : ℕ) (P : Finset ℕ) : ℝ :=
  (∑ p ∈ P, tau (X-m*p)^3) + N * (ell X)^5
theorem cap_nn (X N m : ℕ) (P : Finset ℕ) : 0 ≤ cap X N m P := by
  have he := ell_one X
  exact add_nonneg (sum_nonneg fun p _ => pow_nonneg (tn _) _) (by positivity)

def mass (X M N : ℕ) (P : Finset ℕ) := ∑ m ∈ Icc 1 M, cap X N m P
def diag (X m : ℕ) (P Q : Finset ℕ) :=
  ∑ p ∈ P, (∑ q ∈ Q, |residue X q (m*p)|)^2

def high (X m : ℕ) (P Q : Finset ℕ) (G : ℝ) :=
  ∑ g ∈ (Icc 1 X).filter (fun g : ℕ => G < (g:ℝ) ∧ X.Coprime g),
    (∑ p ∈ P, ∑ q ∈ Q.filter (fun q => g ∣ q), |residue X q (m*p)|)^2

theorem two_sq (x y : ℝ) : (x+y)^2 ≤ 2*x^2+2*y^2 := by
  nlinarith [sq_nonneg (x-y)]

end MX79

