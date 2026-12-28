import Raw58
open Finset Filter
noncomputable section
namespace MX58
open MX MX18 MX19 MX19.Estimate MX19.Estimate.Spec MX19.Family
open scoped FourierTransform ContDiff Classical
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 14000
open Real

variable {q R P A b M k s N Y B W : ℕ} {D : Finset ℕ} {Z : ℝ}
variable {S I : Finset ℕ} {T L F η V : ℝ} {v u : ℕ → ℂ}

open MeasureTheory FourierTransform
variable {χ : ℝ → ℂ} {sg : ℤ} {j : ℕ}

/-- h_i is x_i-U. For negative determinants reflect both frequencies before
this projection. a = c₁ (j₂/g), b = c₂, k = j₁/g. -/
def det (a b k U : ℕ) (x : ℕ × ℕ) :=
  (a:ℤ)*(x.1-(U:ℤ)) - ((b*k:ℕ):ℤ)*(x.2-(U:ℤ))

structure Plane58 (a b k U z : ℕ) (T : Finset (ℕ × ℕ)) (D : Finset ℕ) : Prop where
  cop : a.Coprime k
  pos : 0 < b*k
  box : ∀ x ∈ T, x.1 ≤ 2*U
  live : ∀ x ∈ T, 0 < det a b k U x
  cap : ∀ x ∈ T, (det a b k U x).toNat ≤ 2*z
  inside : ∀ x ∈ T, (det a b k U x).toNat ∈ D

def fibre (a b k U : ℕ) (T : Finset (ℕ × ℕ)) (d : ℕ) :=
  T.filter (fun x => (det a b k U x).toNat = d)
def project (a b k U : ℕ) (T : Finset (ℕ × ℕ)) (v : ℕ × ℕ → ℂ) (d : ℕ) :=
  ∑ x ∈ fibre a b k U T d, v x

variable {a U z : ℕ} {E : Finset (ℕ × ℕ)}
variable (p : Plane58 a b k U z E D)
include p

theorem pair_unique {x y : ℕ × ℕ} (he : x.1 = y.1)
    (hd : det a b k U x = det a b k U y) : x = y := by
  have hb : (0:ℤ) < (b*k:ℕ) := by exact_mod_cast p.pos
  unfold det at hd
  rw [he] at hd
  have ht := mul_left_cancel₀ hb.ne' (sub_right_injective hd)
  exact Prod.ext he (by omega)

theorem line_count (d : ℕ) :
    (fibre a b k U E d).card ≤ 2*U/k+1 := by
  rw [←card_range (2*U/k+1)]
  apply card_le_card_of_injOn (fun x => x.1/k)
  · intro x hx
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (p.box _ (mem_filter.mp hx).1)))
  intro x hx y hy e
  obtain ⟨hx,h⟩ := mem_filter.mp hx
  obtain ⟨hy,g⟩ := mem_filter.mp hy
  have hd : det a b k U x = det a b k U y := by
    have := p.live x hx
    have := p.live y hy
    omega
  have hc : (k:ℤ) ∣ (a*y.1:ℕ) - (a*x.1:ℕ) := by
    refine ⟨(b:ℤ)*(y.2-(x.2:ℤ)),?_⟩
    unfold det at hd
    push_cast at *
    linear_combination -hd
  have hm : x.1%k = y.1%k :=
    Nat.ModEq.cancel_left_of_coprime p.cop.symm.gcd_eq_one (Nat.modEq_iff_dvd.mpr hc)
  apply pair_unique p _ hd
  have h₁ := Nat.mod_add_div x.1 k
  have h₂ := Nat.mod_add_div y.1 k
  change x.1/k = y.1/k at e
  rw [e] at h₁
  omega

theorem box_count :
    E.card ≤ (2*U+1)*(2*z/(b*k)+1) := by
  let L' := range (2*U+1) ×ˢ range (2*z/(b*k)+1)
  rw [show (2*U+1)*(2*z/(b*k)+1) = L'.card by simp [L']]
  apply card_le_card_of_injOn (fun x => (x.1,(det a b k U x).toNat/(b*k)))
  · intro x hx
    exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (p.box x hx)),
      mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (p.cap x hx)))⟩
  intro x hx y hy e
  dsimp only at e
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj e
  apply pair_unique p h₁
  have hp := p.live _ hx
  have hq := p.live _ hy
  have hd : ((b*k:ℕ):ℤ) ∣ ((det a b k U y).toNat:ℤ) - ((det a b k U x).toNat:ℤ) := by
    rw [Int.toNat_of_nonneg hp.le,Int.toNat_of_nonneg hq.le]
    unfold det
    rw [h₁]
    exact ⟨(x.2:ℤ)-y.2,by ring⟩
  have hm : (det a b k U x).toNat%(b*k) = (det a b k U y).toNat%(b*k) :=
    Nat.modEq_iff_dvd.mpr hd
  have he := Nat.mod_add_div (det a b k U x).toNat (b*k)
  have hf := Nat.mod_add_div (det a b k U y).toNat (b*k)
  rw [h₂] at he
  omega

end MX58
