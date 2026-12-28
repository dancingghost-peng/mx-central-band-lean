import Slow60
import Seven60
open Finset Filter
noncomputable section
namespace MX60
open MX59 MX49
open MX MX18 MX19 MX19.Estimate MX19.Estimate.Spec MX58
open scoped FourierTransform ContDiff Classical SchwartzMap
open Real MeasureTheory FourierTransform
set_option autoImplicit false
set_option maxHeartbeats 5400000
set_option maxRecDepth 18000

namespace Scene
variable (s : Scene) {H : ℕ}
structure Coarse (H : ℕ) : Prop where
  big : Slow H
  x : s.X ≤ H^2
  k : s.K.n ≤ H
  r : s.R ≤ H
  u : s.U ≤ H
  short : ∀ j ∈ s.S, j ≤ H^2
  aux : ∀ c ∈ s.C, (c:ℝ) ≤ speed H

structure Limits (H : ℕ) (v : Lane) : Prop where
  R : v.R ≤ H^3
  B : (v.B:ℝ) ≤ speed H^4
  P : v.P ≤ H^4
  A : v.A ≤ H^2
  top : v.topD ≤ (H:ℝ)^5
  F : v.cut H ≤ H^10

theorem aux_nat (a : s.Coarse H) {c : ℕ} (hc : c ∈ s.C) : c ≤ H := by
  have h := a.big.tiny_le (by decide : 1 ≤ 100)
  rw [pow_one] at h
  exact_mod_cast (a.aux c hc).trans h

theorem limits (a : s.Coarse H) (i : s.I) : Limits H (s.selected i) := by
  let v := s.selected i
  have hb := s.valid (mem_sigma.mp i.val.property).1
  have hh := a.big.pos
  have h₀ : 64 ≤ (H:ℝ) := a.big.large.big
  have hh' : (1:ℝ) ≤ H := by linarith
  have hx : v.A*v.V=s.X := s.commonX i.val
  have hv : v.V ≤ H^2 := (Nat.le_of_dvd s.xp hb.vd).trans a.x
  have ha : v.A ≤ H^2 := (Nat.le_of_dvd s.xp (show v.A ∣ s.X from ⟨v.V,hx.symm⟩)).trans a.x
  have hj : v.J₁ ≤ H^2 := a.short _ hb.hj
  have hl : v.J₂ ≤ H^2 := a.short _ hb.hl
  have hp : v.P ≤ H^4 := by
    have h : v.P ∣ v.J₁*v.J₂ := Nat.lcm_dvd_mul ..
    exact (Nat.le_of_dvd (by have := v.large₁;have := v.large₂;positivity) h).trans
      ((Nat.mul_le_mul hj hl).trans (by rw [←pow_add]))
  have hc : (v.c:ℝ) ≤ speed H := a.aux _ hb.hc
  have he : (v.e:ℝ) ≤ speed H := a.aux _ hb.he
  have hB : (v.B:ℝ) ≤ speed H^4 := by
    have hd : i.val.val.1.d ≤ v.c := Nat.le_of_dvd v.hc hb.hd
    have hf : i.val.val.1.f ≤ v.e := Nat.le_of_dvd v.he hb.hf
    have hb' : v.B ≤ v.c*v.c*(v.e*v.e) := by
      have hd' := Nat.pos_of_dvd_of_pos hb.hd v.hc
      have hf' := Nat.pos_of_dvd_of_pos hb.hf v.he
      apply le_trans (Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos v.hc hd') (Nat.mul_pos v.he hf'))
        (Nat.lcm_dvd_mul ..))
      exact Nat.mul_le_mul (Nat.mul_le_mul_left _ hd) (Nat.mul_le_mul_left _ hf)
    apply (Nat.cast_le.mpr hb').trans
    push_cast
    rw [show speed H^4 = speed H*speed H*(speed H*speed H) by ring]
    gcongr <;> unfold speed <;> positivity
  have hC : v.C ≤ (H:ℝ)^5 := by
    unfold Lane.C
    exact_mod_cast (Nat.mul_le_mul a.k hp).trans (show H*H^4 ≤ H^5 by rw [←pow_succ'])
  have hu : v.U ≤ H := a.u
  have hD : v.topD ≤ (H:ℝ)^5 := by
    have hj' : v.j ≤ H^2 := (Nat.le_of_dvd (by have := v.large₁;omega)
      (show v.j ∣ v.J₁ from ⟨v.g,v.j₁⟩)).trans hj
    have hl' : v.v ≤ H^2 := (Nat.le_of_dvd (by have := v.large₂;omega)
      (show v.v ∣ v.J₂ from ⟨v.g,v.j₂⟩)).trans hl
    have hc' : v.c ≤ H := s.aux_nat a hb.hc
    have he' : v.e ≤ H := s.aux_nat a hb.he
    rw [Lane.topD,Lane.a]
    apply le_trans (b:=((H:ℝ)*H^2+H*H^2)*H)
    · push_cast;gcongr
      · exact_mod_cast hl'
      · exact_mod_cast hj'
    nlinarith [mul_le_mul_of_nonneg_right (by linarith : (2:ℝ) ≤ H) (by positivity : 0 ≤ (H:ℝ)^4)]
  have hF : v.cut H ≤ H^10 := by
    have hV := v.hV
    have hc' := v.hc
    have hq := v.Q.pos
    have hB' := hB.trans (a.big.tiny_le (by decide))
    have hq' : 1 ≤ (v.Q.n:ℝ)*v.c := by exact_mod_cast Nat.mul_pos hq hc'
    have hr : (H:ℝ)^(2/1000000000:ℝ) ≤ H := by
      simpa using rpow_le_rpow_of_exponent_le hh' (by norm_num : (2/1000000000:ℝ) ≤ 1)
    rw [Lane.cut,Nat.ceil_le,Lane.Y,div_div_eq_mul_div,Nat.cast_pow]
    apply (mul_le_mul_of_nonneg_right (div_le_self (by have := v.posC;positivity) hq')
      (by positivity)).trans
    apply le_trans (b:=(5*(H:ℝ)^5*(H^2*H))*H)
    · have := v.posC;gcongr;exact_mod_cast hv
    nlinarith [mul_le_mul_of_nonneg_right (by linarith : (5:ℝ) ≤ H) (by positivity : 0 ≤ (H:ℝ)^9)]
  refine ⟨?_,hB,hp,ha,hD,hF⟩
  change v.r.natAbs*(v.A*v.V) ≤ _
  rw [hx]
  exact (Nat.mul_le_mul (hb.size.trans a.r) a.x).trans (by rw [←pow_succ'])
end Scene

end MX60
