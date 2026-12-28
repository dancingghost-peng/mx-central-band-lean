import Factor74
open Finset Filter
noncomputable section
namespace MX74
open MX MX19 MX19.Estimate MX73.Shift
open MX54 (nearInt)
open Real
open scoped FourierTransform Classical ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 20000
variable {H d X M N p r h k U V w T : ℕ} {P : Finset ℕ}

variable {e e' : ℕ × ℕ}
def edges (P : Finset ℕ) := (P ×ˢ P).filter fun e => e.2 ≠ e.1
def lim (r : ℕ) := (2*r)^2

structure Range (d r : ℕ) (P : Finset ℕ) : Prop where
  pos : 0 < r
  interval : P ⊆ Icc r (2*r)
  prime : ∀ p ∈ P, p.Prime
  cop : ∀ p ∈ P, p.Coprime d

theorem valid (a : Range d r P) (he : e ∈ edges P) : Valid d e := by
  obtain ⟨hh,hn⟩ := mem_filter.mp he
  obtain ⟨hp,hq⟩ := mem_product.mp hh
  exact ⟨a.prime _ hp,a.prime _ hq,hn,Nat.coprime_mul_iff_left.mpr ⟨a.cop _ hp,a.cop _ hq⟩⟩

theorem bounds (a : Range d r P) (he : e ∈ edges P) :
    r^2 ≤ prod e ∧ prod e ≤ lim r := by
  obtain ⟨hp,hq⟩ := mem_product.mp (mem_filter.mp he).1
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp (a.interval hp)
  obtain ⟨h₃,h₄⟩ := mem_Icc.mp (a.interval hq)
  rw [lim,sq,sq]
  exact ⟨Nat.mul_le_mul h₁ h₃,Nat.mul_le_mul h₂ h₄⟩

theorem cross (a : Range d r P) (he : e ∈ edges P) (he' : e' ∈ edges P) :
    e.1*e'.1 ≤ lim r ∧ e.2*e'.2 ≤ lim r := by
  obtain ⟨hp,hq⟩ := mem_product.mp (mem_filter.mp he).1
  obtain ⟨hs,ht⟩ := mem_product.mp (mem_filter.mp he').1
  have f := fun i (hi : i ∈ P) => (mem_Icc.mp (a.interval hi)).2
  rw [lim,sq]
  exact ⟨Nat.mul_le_mul (f _ hp) (f _ hs),Nat.mul_le_mul (f _ hq) (f _ ht)⟩

theorem count (a : Range d r P) : (edges P).card ≤ lim r := by
  have hr := a.pos
  have hc : P.card ≤ 2*r := (card_le_card a.interval).trans (by rw [Nat.card_Icc];omega)
  apply (card_le_card (show edges P ⊆ P ×ˢ P from filter_subset ..)).trans
  rw [card_product,lim,sq]
  exact Nat.mul_le_mul hc hc

theorem swapped (v : Valid d e) (v' : Valid d e') (he : prod e = prod e') :
    e' = e ∨ e' = e.swap := by
  have hp : e.1 ∣ e'.1*e'.2 := by rw [show e'.1*e'.2 = e.1*e.2 from he.symm];exact dvd_mul_right ..
  unfold prod at he
  rcases v.one.dvd_mul.mp hp with h|h
  · have h1 := (Nat.prime_dvd_prime_iff_eq v.one v'.one).mp h
    rw [←h1] at he
    exact Or.inl (Prod.ext h1.symm (Nat.eq_of_mul_eq_mul_left v.one.pos he).symm)
  have h1 := (Nat.prime_dvd_prime_iff_eq v.one v'.two).mp h
  rw [←h1,mul_comm e'.1 e.1] at he
  exact Or.inr (Prod.ext (Nat.eq_of_mul_eq_mul_left v.one.pos he).symm h1.symm)

theorem twice (a : Range d r P) (he : e ∈ edges P) :
    ((edges P).filter (fun t => prod e = prod t)).card ≤ 2 := by
  have hs : (edges P).filter (fun t => prod e = prod t) ⊆ {e,e.swap} := by
    intro t ht
    have g := mem_filter.mp ht
    simpa using swapped (valid a he) (valid a g.1) g.2
  exact (card_le_card hs).trans (by simpa using card_insert_le e ({e.swap}:Finset (ℕ × ℕ)))

end MX74
