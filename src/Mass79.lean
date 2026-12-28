import Project79
import Six79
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

theorem massU (e : Env H 0) (hx : H ≤ X) (hu : X < 2*H) (w : Window H X M N P Q) :
    U H (mass X M N P) 1 65 := by
  have hm : U H ((M:ℝ)*N) 1 0 := ⟨e.room,by positivity,by simpa using
    (show (M:ℝ)*N ≤ H by exact_mod_cast w.side)⟩
  have hn : 0 ≤ mass X M N P := sum_nonneg fun _ _ => cap_nn ..
  apply (((cost e hx hu).add (hm.mul ((e.logplus hu).npow 5)) e.two
    (by norm_num) le_rfl (by norm_num [slack76])).relax rfl (by norm_num [slack76])).down hn
  rw [mass]
  simp only [cap,sum_add_distrib,sum_const,Nat.card_Icc,Nat.add_sub_cancel,
    nsmul_eq_mul]
  rw [←mul_assoc (M:ℝ) (N:ℝ)]
  exact add_le_add ((project w).trans (joint X)) le_rfl

def normF (M : ℕ) (f : ℕ → ℝ) := ∑ m ∈ Icc 1 M, f m ^ 2
def goodF (f : ℕ → ℝ) := ∀ m, 0 < m → 0 ≤ f m ∧ f m ≤ MX53.B*tau m
theorem norm_nn (M : ℕ) (f : ℕ → ℝ) : 0 ≤ normF M f := sum_nonneg fun _ _ => sq_nonneg _
theorem scaleF (e : Env H 0) (w : Window H X M N P Q) (hf : goodF f) :
    U H (normF M f * N) 1 5 := by
  have hl : M ≤ H := (Nat.le_mul_of_pos_right M w.low).trans w.side
  have hu : M < 2*H := by have := e.room.big; omega
  have hm : U H ((M:ℝ)*N) 1 0 := ⟨e.room,by positivity,by simpa using
    (show (M:ℝ)*N ≤ H by exact_mod_cast w.side)⟩
  have hb : MX53.B^2 ≤ MX76.G76 := by
    apply le_trans _ (le_add_of_nonneg_right (exp_pos _).le)
    unfold MX53.B
    rw [←pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (by decide)
  have hi := ((e.c (sq_nonneg _) hb).mul (hm.mul ((e.logplus hu).npow 4))).relax
    (by norm_num : (0:ℝ)+(1+0*4)=1)
    (by norm_num [slack76] : slack76 + (0 + (1+slack76)*4) ≤ 5)
  apply hi.down (mul_nonneg (norm_nn M f) (Nat.cast_nonneg _))
  have ha : normF M f ≤ MX53.B^2 * MX53.bowl M := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (MX53.moment M) (sq_nonneg _))
    rw [mul_sum]
    apply sum_le_sum
    intro m h
    have h1 := hf m (mem_Icc.mp h).1
    simpa only [mul_pow] using pow_le_pow_left₀ h1.1 h1.2 2
  exact (mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg N)).trans_eq (by unfold MX53.bowl;ring)

end MX79

