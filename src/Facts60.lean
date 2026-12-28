import Source60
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

namespace Scene.Valid
variable {s : Scene} {b : Tuple} (a : s.Valid b)

include a
theorem vd : b.V ∣ s.X := Nat.lcm_dvd a.hu a.hv
theorem vp : 0 < b.V := Nat.pos_of_dvd_of_pos a.vd s.xp
theorem recover : s.X/b.V*b.V=s.X := Nat.div_mul_cancel a.vd
theorem bp : 0 < b.B := by
  have hc := (s.aux _ a.hc).1.pos
  have he := (s.aux _ a.he).1.pos
  exact Nat.lcm_pos (Nat.mul_pos hc (Nat.pos_of_dvd_of_pos a.hd hc))
    (Nat.mul_pos he (Nat.pos_of_dvd_of_pos a.hf he))

theorem primitive {n : ℕ} (hc : b.c.Coprime n) (he : b.e.Coprime n) :
    b.B.Coprime n :=
  ((hc.mul_left (hc.of_dvd_left a.hd)).mul_left (he.mul_left
    (he.of_dvd_left a.hf))).of_dvd_left (Nat.lcm_dvd_mul ..)

theorem bv : b.B.Coprime b.V :=
  (a.primitive (s.aux _ a.hc).2.1 (s.aux _ a.he).2.1).of_dvd_right a.vd

theorem common : Nat.lcm b.T₁ b.T₂ = b.V*b.B := by
  have hd : b.T₁ ∣ b.V*b.B := by
    rw [mul_comm]
    exact Nat.mul_dvd_mul (Nat.dvd_lcm_left ..) (Nat.dvd_lcm_left ..)
  have he : b.T₂ ∣ b.V*b.B := by
    rw [mul_comm]
    exact Nat.mul_dvd_mul (Nat.dvd_lcm_right ..) (Nat.dvd_lcm_right ..)
  refine Nat.dvd_antisymm (Nat.lcm_dvd hd he) ?_
  rw [←a.bv.symm.lcm_eq_mul]
  exact Nat.lcm_dvd
    (Nat.lcm_dvd ((dvd_mul_left ..).trans (Nat.dvd_lcm_left ..))
      ((dvd_mul_left ..).trans (Nat.dvd_lcm_right ..)))
    (Nat.lcm_dvd ((dvd_mul_right ..).trans (Nat.dvd_lcm_left ..))
      ((dvd_mul_right ..).trans (Nat.dvd_lcm_right ..)))

omit a in
theorem short_aux {c j : ℕ} (hc : c ∈ s.C) (hj : j ∈ s.S) : c.Coprime j :=
  (Nat.coprime_primes (s.aux _ hc).1 (s.short _ hj).1).mpr (ne_of_lt ((s.aux _ hc).2.2 _ hj))

theorem auxP : b.B.Coprime b.P :=
  (a.primitive ((short_aux a.hc a.hj).mul_right (short_aux a.hc a.hl))
    ((short_aux a.he a.hj).mul_right (short_aux a.he a.hl))).of_dvd_right (Nat.lcm_dvd_mul ..)

theorem shortP : b.j=b.j₀*b.g ∧ b.l=b.l₀*b.g ∧ b.P=b.j*b.l₀ ∧ b.P=b.l*b.j₀ ∧
    (b.c*b.l₀).Coprime b.j₀ ∧ Squarefree b.P := by
  have hj := (s.short _ a.hj).1
  have hl := (s.short _ a.hl).1
  by_cases h : b.j=b.l
  · simp [Tuple.j₀,Tuple.l₀,Tuple.P,Tuple.g,h,hl.squarefree]
  have he := (Nat.coprime_primes hj hl).mpr h
  simp only [Tuple.j₀,Tuple.l₀,if_neg h,Tuple.P,Tuple.g,he.gcd_eq_one,he.lcm_eq_mul,mul_one]
  exact ⟨trivial,trivial,trivial,mul_comm ..,(short_aux a.hc a.hj).mul_left he.symm,
    Nat.squarefree_mul_iff.mpr ⟨he,hj.squarefree,hl.squarefree⟩⟩
end Scene.Valid

end MX60
