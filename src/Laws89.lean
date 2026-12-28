import Tail89
open Finset Filter Real
noncomputable section
namespace MX89
open MX MX19 MX48 MX53
open scoped Classical Topology
set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 16000
variable {H X q t l n d m p v i j r k N : ℕ} {Q S : Finset ℕ} {B Z : ℝ}

open ArithmeticFunction
/-- Raw progression discrepancy with a main term common to unit classes. -/
def pairLaw (j : ℕ) (M : ℕ → ℕ → ℝ) (C : ℝ) :=
  0 ≤ C ∧ (∀ q, M q 0 = 0) ∧ ∀ q u : ℕ, 2 ≤ q → 1 ≤ u → ∀ a ∈ MX86.classes q,
  |MX86.raw (free j) u q a - M q u| ≤
    C*((u:ℝ)^(1/3:ℝ)+(q:ℝ)^(1/2:ℝ)) * (u:ℝ)^(1/1000:ℝ)

/-- Unit-class special case of Pongsriiam--Vaughan (2015), Theorem 1.1, epsilon=1/1000. -/
def PV : Prop := ∃ (M : ℕ → ℕ → ℝ) (C : ℝ), pairLaw 2 M C

/-- Heath-Brown (1986), Theorem 2, restricted to unit classes.
    The envelope is for free d3, all endpoints and all moduli 2..P. -/
def HB : Prop :=
  ∃ (M : ℕ → ℕ → ℝ) (C : ℝ), 0 ≤ C ∧ (∀ q, M q 0 = 0) ∧
    ∀ N P : ℕ, 2 ≤ N → 1 ≤ P → P ≤ N → ∃ E : ℕ → ℝ,
      (∀ q ∈ Icc 2 P, 0 ≤ E q ∧ ∀ u ∈ Icc 1 N, ∀ a ∈ MX86.classes q,
        |MX86.raw (free 3) u q a - M q u| ≤ E q) ∧
      (∑ q ∈ Icc 2 P, E q) ≤ C*(N:ℝ)^(40/51+1/1000:ℝ)*(P:ℝ)^(7/17:ℝ)

def M1 (q u : ℕ) : ℝ := ↑(u/q)
theorem first_law : pairLaw 1 M1 1 := by
  refine ⟨zero_le_one,fun q => by simp [M1],?_⟩
  intro q u hq hu a ha
  obtain ⟨ha,hc⟩ := mem_filter.mp ha
  have hlt := mem_range.mp ha
  have ha0 : 0<a := by
    by_contra! h
    rw [show a=0 by omega,Nat.coprime_zero_right] at hc
    omega
  let S := (Icc 1 u).filter fun n => n%q=a
  have e : MX86.raw (free 1) u q a = (S.card:ℝ) := by
    rw [MX86.raw]
    have h (n : ℕ) (hn : n ∈ Icc 1 u) : free 1 n * MX86.hit q a n =
        if n%q=a then (1:ℝ) else 0 := by
      have hp := (mem_Icc.mp hn).1
      simp [free,dz,zeta_apply,show n ≠ 0 by omega,MX86.hit]
    rw [sum_congr rfl h,←sum_filter,sum_const,nsmul_eq_mul,mul_one]
  have low : u/q ≤ S.card := by
    rw [←card_range (u/q)]
    apply card_le_card_of_injOn (fun k => a+q*k)
    · intro k hk
      have h := (Nat.le_div_iff_mul_le (by omega : 0<q)).mp
        (show k+1≤u/q from mem_range.mp hk)
      rw [mul_comm, mul_add,mul_one] at h
      change a+q*k ∈ S
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,by simp [Nat.mod_eq_of_lt hlt]⟩
    intro i _ j _ h
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0<q) (Nat.add_left_cancel h)
  have high : S.card ≤ u/q+1 := by
    rw [←card_range (u/q+1)]
    apply card_le_card_of_injOn (fun k => k/q)
    · intro k hk;exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right
        (mem_Icc.mp (mem_filter.mp hk).1).2))
    intro i hi j hj he
    change i/q=j/q at he
    exact (Nat.mod_add_div i q).symm.trans (by
      rw [(mem_filter.mp hi).2,he,←(mem_filter.mp hj).2,Nat.mod_add_div])
  rw [e,M1,abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr low))]
  have hu' : (1:ℝ) ≤ u := by exact_mod_cast hu
  have h1 : 1 ≤ (u:ℝ)^(1/3:ℝ) := one_le_rpow hu' (by norm_num)
  have h2 : 1 ≤ (u:ℝ)^(1/1000:ℝ) := one_le_rpow hu' (by norm_num)
  have h3 : 0 ≤ (q:ℝ)^(1/2:ℝ) := by positivity
  refine le_trans (b:=(1:ℝ)) ?_ (one_le_mul_of_one_le_of_one_le (by linarith) h2)
  have h := (Nat.cast_le (α:=ℝ)).mpr high
  push_cast at h
  linarith

theorem envelope_le {E : ℝ} {M : ℕ → ℕ → ℝ} {f : ℕ → ℝ}
    (h0 : 0≤E) (hm : M q 0 = 0)
    (he : ∀ u ∈ Icc 1 N, ∀ a ∈ MX86.classes q, |MX86.raw f u q a - M q u| ≤ E) :
    MX88.envelope f M N q ≤ E := by
  apply max'_le
  intro z hz
  rcases mem_insert.mp hz with rfl|h
  · exact h0
  obtain ⟨⟨u,a⟩,hu,rfl⟩ := mem_image.mp h
  obtain ⟨ht,ha⟩ := mem_product.mp hu
  by_cases e : u=0
  · subst u;simpa [MX86.raw,hm] using h0
  exact he u (mem_Icc.mpr ⟨by omega,(mem_Icc.mp ht).2⟩) a ha
end MX89
