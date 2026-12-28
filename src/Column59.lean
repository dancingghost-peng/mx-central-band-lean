import Zero59
open Finset Filter
noncomputable section
namespace MX59
open MX MX18 MX19 MX19.Estimate MX19.Estimate.Spec MX58
open scoped FourierTransform ContDiff Classical SchwartzMap
open Real MeasureTheory FourierTransform
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 18000

variable {H : ℕ} {C T Q : ℝ}

structure Column (t : Rows H) (S : Finset ℕ) (Q T : ℝ) where
  K : ℕ
  P : ℕ
  m : ℤ
  hk : 0 < K
  hp : 0 < P
  nz : 0 < m.natAbs
  divs : (m.natAbs.divisors.card:ℝ) ≤ T
  inj : Set.InjOn (fun i => (t.v i).k) ↑S
  per : ∀ i ∈ S, (t.v i).P=P
  arg : ∀ i ∈ S, -(t.v i).A*(t.v i).D=m
  range : ∀ i ∈ S, K ≤ 2*(t.v i).k ∧ (t.v i).k ≤ 5*K
  ampl : ∀ i ∈ S, ‖t.w i‖*(t.v i).Y ≤ T*Q

theorem zero_column (hc : 0 ≤ C) (ht : 0 ≤ T) (hq : 0 ≤ Q)
    (h : ∀ v : Row H, ‖v.dual 0‖ ≤
      C*v.Y/((v.k:ℝ)*v.P)*‖signedKl (-v.A*v.D) 0 (v.k*v.P)‖)
    (t : Rows H) (S : Finset ℕ) (e : Column t S Q T) :
    ∑ i ∈ S, ‖t.w i*(t.v i).dual 0‖ ≤ 10*C*T^2*Q := by
  have hk := e.hk
  have hp := e.hp
  have hr := MX50.ram_any (z:=e.m) (S.image (fun i => (t.v i).k)) (M:=5*e.K)
    (by
      intro k h
      obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      exact ⟨(t.v i).hk,(e.range i hi).2⟩) hp e.nz
  rw [sum_image e.inj] at hr
  let D := 2*C*(T*Q)/((e.K:ℝ)*e.P)
  have hd : 0 ≤ D := by unfold D; positivity
  apply le_trans (b:=D*∑ i ∈ S, ‖signedKl e.m 0 ((t.v i).k*e.P)‖)
  · rw [mul_sum]
    apply sum_le_sum
    intro i hi
    rw [norm_mul]
    apply (mul_le_mul_of_nonneg_left (h _) (norm_nonneg _)).trans
    rw [e.arg i hi,e.per i hi,←mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    have hy := (t.v i).hy
    have hv := (t.v i).hk
    have hj : (e.K:ℝ) ≤ 2*(t.v i).k := by exact_mod_cast (e.range i hi).1
    unfold D
    rw [←mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
    calc
      _ = C*(‖t.w i‖*(t.v i).Y)*((e.K:ℝ)*e.P) := by ring
      _ ≤ C*(T*Q)*((2*(t.v i).k:ℝ)*e.P) := 
        mul_le_mul (mul_le_mul_of_nonneg_left (e.ampl i hi) hc)
          (mul_le_mul_of_nonneg_right hj (by positivity)) (by positivity) (by positivity)
      _ = _ := by ring
  apply (mul_le_mul_of_nonneg_left hr hd).trans
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left e.divs (by positivity)) hd).trans
  unfold D
  push_cast
  apply le_of_eq
  field_simp
  ring

end MX59
