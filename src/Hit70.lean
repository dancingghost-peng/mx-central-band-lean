import Bound70
open Finset Filter
noncomputable section
namespace MX70
open MX MX66 MX66G MX66J
open MX48 (Qs)
open scoped FourierTransform Classical
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
variable {H d X q n k j c L : ℕ} {s : MX66.Scene} {r : ℤ}

open MX50 MX53
variable {i : Shape} {m : ℕ}

theorem hits (divs : Divs H) (hn : n.Coprime X) (hb : 1 < n)
    (hu : X < 2*H) (hp : 4 ≤ H) (hm : n*m ≤ 20*H) (d : ℕ) :
    (∑ q ∈ MX69.modSet X d, if n*m%q = X%q then (1:ℝ) else 0) ≤ MX50.T H := by
  have hx : n*m ≠ X := by
    intro he
    have hd : n ∣ X := ⟨m,he.symm⟩
    have hh := hn.of_dvd_right hd
    simp at hh
    omega
  have nz : gap X (n*m) ≠ 0 := by unfold gap;omega
  have hs : ((MX69.modSet X d).filter (fun q => n*m%q = X%q)) ⊆ (gap X (n*m)).divisors := by
    intro q hq
    have hc := Nat.modEq_iff_dvd.mp (show X ≡ n*m [MOD q] from (mem_filter.mp hq).2.symm)
    refine Nat.mem_divisors.mpr ⟨?_,nz⟩
    unfold gap
    exact_mod_cast Int.natAbs_dvd_natAbs.mpr hc
  rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one]
  apply (Nat.cast_le.mpr (card_le_card hs)).trans
  apply divs
  have h : 20*H ≤ H^8 := by
    rw [pow_succ]
    exact Nat.mul_le_mul_right H ((show 20 ≤ 4^7 by decide).trans (by gcongr))
  unfold gap
  omega

theorem counts (f : MX66G.Frame H i d) (divs : Divs H)
    (hn : n.Coprime X) (hb : 1 < n) (hn' : n ≤ 4*i.n.n) (hu : X < 2*H) :
    (∑ q ∈ MX69.modSet X d, MX53.unitCost i.m.span i.m.n X q n) ≤ 55*i.m.n*MX50.T H := by
  have hh := f.h
  have ht : 1 ≤ MX50.T H := Real.one_le_rpow hh.le (by norm_num : (0:ℝ) ≤ 1/10000)
  have hM := i.m.pos
  have hQ := (Qs d).pos
  have card : i.m.span.card ≤ 5*i.m.n := by
    rw [MX48.Scale.span,Nat.card_Icc];omega
  have hcard : (MX69.modSet X d).card ≤ 5*(Qs d).n :=
    (card_filter_le ..).trans (by rw [MX48.Scale.span,Nat.card_Icc];omega)
  unfold MX53.unitCost
  rw [sum_add_distrib,sum_comm]
  have ha : (∑ m ∈ i.m.span, ∑ q ∈ MX69.modSet X d,
      if n*m%q=X%q then (1:ℝ) else 0) ≤ (5*i.m.n:ℝ)*MX50.T H := by
    apply le_trans (b:=∑ _m ∈ i.m.span, MX50.T H)
    · refine sum_le_sum fun m hm => hits divs hn hb hu f.big ?_ d
      apply (Nat.mul_le_mul hn' (mem_Icc.mp hm).2).trans
      exact (show 4*i.n.n*(5*i.m.n)=20*(i.m.n*i.n.n) by ring).le.trans
        (Nat.mul_le_mul_left _ f.vol)
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast card) (zero_le_one.trans ht)
  have hc : (∑ q ∈ MX69.modSet X d, 5*(i.m.n:ℝ)/q) ≤ 50*i.m.n := by
    apply le_trans (b:=∑ _q ∈ MX69.modSet X d, 10*(i.m.n:ℝ)/(Qs d).n)
    · refine sum_le_sum fun q hq => ?_
      have h := (mem_Icc.mp (mem_filter.mp hq).1).1
      have h₀ : 0 < q := by omega
      have h₁ : ((Qs d).n:ℝ) ≤ 2*q := by exact_mod_cast (show (Qs d).n ≤ 2*q by omega)
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith [mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α:=ℝ) i.m.n)]
    rw [sum_const,nsmul_eq_mul]
    apply (mul_le_mul_of_nonneg_right (by exact_mod_cast hcard :
      ((MX69.modSet X d).card:ℝ) ≤ 5*(Qs d).n) (by positivity :
      0 ≤ 10*(i.m.n:ℝ)/(Qs d).n)).trans
    apply le_of_eq
    field_simp
    <;> ring
  exact (add_le_add ha hc).trans (by nlinarith [mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α:=ℝ) i.m.n)])
end MX70
