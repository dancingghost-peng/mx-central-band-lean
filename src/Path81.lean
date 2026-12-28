import Trace81
import Join81
import Amplitude81
open Finset Filter
noncomputable section
namespace MX81
open MX Real MX79
open MX80
open scoped FourierTransform ComplexConjugate
open MX53 (tau tn)
open MX76 (Env slack76 environs)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
variable {H X M N m n p q r g t a b k s w v l u i j d : ℕ}
variable {P Q S : Finset ℕ} {G A B U : ℝ} {c f : ℕ → ℝ}

def arch (T : MX18.Test) (X : ℕ) (a : ℝ) (x : Trip) : ℂ :=
  ((a:ℂ)*𝓕 T.f (x.2.2*a)) * (𝐞 ((x.2.2:ℝ)*X/x.1*a):ℂ)

def path (T : MX18.Test) (X N b : ℕ) (S : Finset ℕ) (U : ℝ)
    (i : ℕ × ℕ) (a : ℝ) : ℂ :=
  ∑ x ∈ support X N b i.1 i.2 S U, arch T X a x * (𝐞 (angle X i.1 i.2 x):ℂ)

theorem at_cell (T : MX18.Test) (X N b : ℕ) (S : Finset ℕ) (U : ℝ)
    (i : ℕ × ℕ) :
    path T X N b S U i (i.1.lcm i.2:ℝ)⁻¹ = fullCell T X N b i.1 i.2 S U := by
  rw [path,fullCell]
  apply sum_congr rfl
  intro x hx
  rw [factor]
  simp only [arch,amp,Complex.ofReal_inv,div_eq_mul_inv,mul_inv,mul_assoc]

def panel (H : ℕ) (B : ℝ) :=
  (box H B ×ˢ box H B).filter fun i => (i.1.gcd i.2:ℝ) ≤ gate H

theorem maximal81 (T : MX18.Test) (hr : 0<H) (X N b : ℕ) (S : Finset ℕ) (U : ℝ)
    (hn : 0 ≤ A)
    (he : A * (cap81 H B/H)^2 <
      ∑ i ∈ panel H B, ‖fullCell T X N b i.1 i.2 S U‖^2) :
    ∃ a c : ℝ, 0≤a ∧ a<c ∧ c≤cap81 H B/H ∧
      A*(c-a)^2 < ∑ i ∈ panel H B, ‖path T X N b S U i c - path T X N b S U i a‖^2 := by
  have hl : 0 ≤ logScale H := Real.log_nonneg (by
    have h1 : (1:ℝ) ≤ H := by exact_mod_cast hr
    linarith)
  have hc : 0 ≤ cap81 H B/H := by unfold cap81 gate; positivity
  by_contra! hh
  apply he.not_ge
  have ht (i) (hi : i ∈ panel H B) :
      0 ≤ (i.1.lcm i.2:ℝ)⁻¹ ∧ (i.1.lcm i.2:ℝ)⁻¹ ≤ cap81 H B/H := by
    obtain ⟨ht,hg⟩ := mem_filter.mp hi
    obtain ⟨ha,hb⟩ := mem_product.mp ht
    have hpos := Nat.lcm_pos (pos_q ha) (pos_q hb)
    refine ⟨by positivity,?_⟩
    rw [←one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul,mul_comm (cap81 H B)]
    exact box_volume ha hb hg
  have ht' := trace_grid (I:=panel H B) (path T X N b S U)
    (fun i => (i.1.lcm i.2:ℝ)⁻¹) hn hc ht (fun i _ => by simp [path,arch]) hh
  simpa only [at_cell] using ht'

end MX81

