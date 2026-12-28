import Finish73
open Finset Filter
noncomputable section
namespace MX73
open MX MX19 MX19.Estimate 
open MX48 (moduli bands band oriented Perm undo preserve invert tile low cut rough)
open MX55 (active55 tileSum highTile activeTags size routeB routeT routeW sorted55 perm55)
open MX71 (fits hasSingle)
open scoped FourierTransform Classical
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
variable {H d X q n k j c t : ℕ} {e : MX48.Ax} {x : Four}

open MX72 (keep D centralTags pack okP err)
open MX53 (Room tau tn)
open Real
variable {P V Q : Finset ℕ} {v w : ℕ} {B : ℝ}

namespace Shift
variable {A : Finset ℕ} {M N p r : ℕ}


variable {α β : ℕ → ℂ}
def pop (M : ℕ) (A : Finset ℕ) (α β : ℕ → ℂ) (w : ℕ) : ℂ :=
  ∑ m ∈ Icc M (2*M), ∑ n ∈ A, if (m*n).Coprime w then β m * α n else 0

def disc (M : ℕ) (A : Finset ℕ) (α β : ℕ → ℂ) (X w : ℕ) :=
  raw M A α β X w - pop M A α β w / (w.totient:ℂ)

def inc (M : ℕ) (A : Finset ℕ) (α β : ℕ → ℂ) (X d p : ℕ) :=
  disc M A α β X (d*p) - disc M A α β X d / (p:ℂ)

def clear (H M : ℕ) (β : ℕ → ℂ) :=
  ∀ m ∈ Icc M (2*M), β m ≠ 0 → m ∈ MX72.roughs H

theorem base_eq (b : Block H M N A) (hc : clear H M β)
    (pp : p.Prime) (ps : (p:ℝ) ≤ cut H) (α : ℕ → ℂ) (d : ℕ) :
    pop M A α β (d*p) = pop M A α β d := by
  apply sum_congr rfl
  intro m hm
  apply sum_congr rfl
  intro n hn
  by_cases h : β m = 0
  · simp [h]
  have hk : m.Coprime p := by
    apply Nat.Coprime.symm
    apply pp.coprime_iff_not_dvd.mpr
    intro hd
    obtain ⟨hw,he⟩ := mem_filter.mp (hc m hm h)
    exact (he p (Nat.mem_primeFactors.mpr
      ⟨pp,hd,(show 0 < m from (mem_Icc.mp hw).1).ne'⟩)).not_ge ps
  have hj := Nat.coprime_mul_iff_left.mpr ⟨hk,short_cp b pp ps hn⟩
  simp only [Nat.coprime_mul_iff_right,and_iff_left hj]

theorem center (b : Block H M N A) (hc : clear H M β) (hd : 0 < d)
    (pp : p.Prime) (ps : (p:ℝ) ≤ cut H) (hp : ¬p ∣ d) (α : ℕ → ℂ) (X : ℕ) :
    inc M A α β X d p = term M A α β X d p -
      pop M A α β d / ((d.totient:ℂ)*p*((p-1:ℕ):ℂ)) := by
  have hn := pp.one_lt
  have h1 : (d.totient:ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hd).ne'
  have h2 : (p:ℂ) ≠ 0 := by exact_mod_cast pp.ne_zero
  have h3 : (p:ℂ)-1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hn.ne')
  rw [inc,disc,disc,base_eq b hc pp ps,Nat.totient_mul (pp.coprime_iff_not_dvd.mpr hp).symm,
    Nat.totient_prime pp,Nat.cast_mul,Nat.cast_sub hn.le,Nat.cast_one,term]
  field_simp
  ring

theorem pop_le (b : Block H M N A) (ha : ∀ n ∈ A, ‖α n‖ ≤ 1)
    (hb : ∀ m ∈ Icc M (2*M), ‖β m‖ ≤ 1) (d : ℕ) :
    ‖pop M A α β d‖ ≤ 4*M*(N:ℝ) := by
  apply le_trans (b:=∑ _ ∈ Icc M (2*M), ∑ _ ∈ A, (1:ℝ))
  · apply (norm_sum_le ..).trans
    apply sum_le_sum
    intro m hm
    apply (norm_sum_le ..).trans
    apply sum_le_sum
    intro n hn
    split
    · rw [norm_mul];exact mul_le_one₀ (hb _ hm) (norm_nonneg _) (ha _ hn)
    simp
  have h := b.m
  have hs : (Icc M (2*M)).card ≤ 2*M := by rw [Nat.card_Icc];omega
  have ht : A.card ≤ 2*N := (card_le_card b.size).trans (by rw [Nat.card_Icc];omega)
  rw [sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,mul_one]
  apply (mul_le_mul (Nat.cast_le.mpr hs) (Nat.cast_le.mpr ht) (Nat.cast_nonneg _)
    (Nat.cast_nonneg _)).trans
  push_cast;apply le_of_eq;ring
end Shift
end MX73
