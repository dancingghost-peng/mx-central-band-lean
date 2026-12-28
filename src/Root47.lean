import Power47
open MeasureTheory Filter Set Real
open scoped Topology UpperHalfPlane ENNReal ContDiff
noncomputable section
namespace MX19
namespace Estimate
namespace Spec
set_option autoImplicit false
set_option maxHeartbeats 900000

open scoped MatrixGroups Modular Pointwise ComplexInnerProductSpace
open CongruenceSubgroup ModularGroup Finset
open scoped Classical
open DirichletCharacter
open scoped Real
variable {q m N b : ℕ} {a : ℕ → ℂ} {w : ℝ → ℝ} {B : Expansion45}
open scoped ComplexConjugate
variable [Fact q.Prime] {χ : Char45 q} {J : List Local46} {G : ℂ → ℂ}
    {δ : Fin m → ℂ} {ψ : AddChar (ZMod q) ℂ}


variable {p : ℕ} {z : Fin m → ℂ}

theorem reciprocal47 (u : absolute44 a) (hp : p.Prime)
    (b : ℂ) (h : (p:ℝ) < ‖b‖) :
    Summable fun k : ℕ => a (p^k) * (b⁻¹)^k := by
  have hp1 : 1 < (p:ℝ) := by exact_mod_cast hp.one_lt
  have hp0 : (0:ℝ) < p := by linarith
  have hb : 0 < ‖b‖ := hp0.trans h
  let σ := Real.log ‖b‖ / Real.log p
  have hl : 0 < Real.log p := Real.log_pos hp1
  have hs : 1 < σ := by
    unfold σ
    rw [lt_div_iff₀ hl,one_mul]
    exact Real.log_lt_log hp0 h
  have e : (p:ℝ)^σ = ‖b‖ := by
    rw [Real.rpow_def_of_pos hp0,mul_comm]
    unfold σ
    rw [div_mul_cancel₀ _ hl.ne',Real.exp_log hb]
  apply Summable.of_norm
  refine ((u σ hs).comp_injective (Nat.pow_right_injective hp.two_le)).congr ?_
  intro k
  simp only [Function.comp_apply,Nat.cast_pow,norm_mul,norm_pow,norm_inv,inv_pow,
    ← Real.rpow_natCast_mul hp0.le,mul_comm (k:ℝ) σ,Real.rpow_mul_natCast hp0.le,e,div_eq_mul_inv]

theorem rootBound47 (u : absolute44 a) (hp : p.Prime)
    (law : coeffLaw47 a p z) (i : Fin m) : ‖z i‖ ≤ (p:ℝ) := by
  by_contra! h
  have hi : z i ≠ 0 := norm_pos_iff.mp ((show (0:ℝ) ≤ p by positivity).trans_lt h)
  have e := powerInv47 law (reciprocal47 u hp (z i) h)
  have r : det47 z (z i)⁻¹ = 0 := by
    unfold det47
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [mul_inv_cancel₀ hi,sub_self])
  rw [r,zero_mul] at e
  exact zero_ne_one e

theorem scaled47 (hp : p.Prime) (ha : Mult44 a)
    {n : ℕ} (hn : ¬p ∣ n) (k j : ℕ) :
    (if p^j ∣ p^k*n then a (p^k*n/p^j) else 0) =
    (if j ≤ k then a (p^(k-j)) else 0)*a n := by
  have hc := hp.coprime_iff_not_dvd.mpr hn
  have e : p^j ∣ p^k*n ↔ j ≤ k :=
    (hc.pow_left j).dvd_mul_right.trans (Nat.pow_dvd_pow_iff_le_right hp.one_lt)
  by_cases b : j ≤ k
  · rw [if_pos (e.mpr b),if_pos b,mul_comm _ n,
      Nat.mul_div_assoc n ((Nat.pow_dvd_pow_iff_le_right hp.one_lt).mpr b),
      Nat.pow_div b hp.pos,mul_comm n,ha.mul (hc.pow_left _)]
  · rw [if_neg (mt e.mp b),if_neg b,zero_mul]

theorem removeLocal47 [hp : Fact p.Prime] (ha : Mult44 a) (a0 : a 0 = 0)
    (law : coeffLaw47 a p z) (b : ℕ) :
    (1:Char45 p) b * a b =
    ∑ j, elem45 z j * (if p^j.val ∣ b then a (b/p^j.val) else 0) := by
  by_cases h : b = 0
  · simp [h,a0]
  obtain ⟨k,n,hn,rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd h p hp.out.ne_one
  simp only [scaled47 hp.out ha hn,← mul_assoc,← Finset.sum_mul,law k]
  cases k with
  | zero =>
    have r : IsUnit (n:ZMod p) := (ZMod.isUnit_iff_coprime n p).mpr
      (hp.out.coprime_iff_not_dvd.mpr hn).symm
    simp [MulChar.one_apply r]
  | succ k => simp [pow_succ,MulChar.map_zero]

def eulerFromLaw47 [hp : Fact p.Prime] (ha : Mult44 a) (a0 : a 0 = 0)
    (u : absolute44 a) (law : coeffLaw47 a p z) : Euler45 a p m :=
  ⟨z,rootBound47 u hp.out law,removeLocal47 ha a0 law⟩

end Spec
end Estimate
end MX19
