import Column24
open Finset
open MeasureTheory Real FourierTransform
open scoped FourierTransform ContDiff
noncomputable section
namespace MX19
set_option autoImplicit false
set_option maxHeartbeats 2200000
open MX18
open Filter
open MX
open scoped Classical
namespace Estimate

open Family
variable {P s q X R M b a k : ℕ} {D S : Finset ℕ} {v w : ℕ → ℂ} {C U Y Z : ℝ}

structure Layer (q X P s R M : ℕ) (D : Finset ℕ) (δ : ℕ) : Prop where
  eqn : q*R = s*P
  pos : 0 < q ∧ 0 < R ∧ 0 < s ∧ 0 < P
  old : M ∣ R
  cp : ∀ d ∈ D, P.Coprime (X*d)
  lack : δ = 1 ∨ (δ.Prime ∧ δ ∣ P ∧ ¬ δ ∣ q)

variable {δ : ℕ}
theorem Layer.fibre (u : Layer q X P s R M D δ) (hb : b ∈ M.divisors)
    (hn : (dst D b X k).Nonempty) :
    b ≤ s ∧ b*δ ≤ R ∧ 0 < δ := by
  obtain ⟨d,h⟩ := hn
  have hd := slice_mem (slice_mem h)
  have hb' := (Nat.mem_divisors.mp hb).1.trans u.old
  have ht : b ∣ X * (smallB b X * (k*d)) := ((cancel_old (Nat.pos_of_mem_divisors hb) X _).1).mpr
    (dvd_mul_right _ _)
  have hv : b ∣ s*P := u.eqn ▸ dvd_mul_of_dvd_right hb' q
  have he := (u.cp _ hd).of_dvd_right ht
  refine ⟨Nat.le_of_dvd u.pos.2.2.1 (he.symm.dvd_of_dvd_mul_right hv),?_⟩
  rcases u.lack with e|⟨h₁,h₂,h₃⟩
  · rw [e,mul_one]
    exact ⟨Nat.le_of_dvd u.pos.2.1 hb',by decide⟩
  · exact ⟨(missing_factor h₁ u.eqn h₃ h₂ (u.cp _ hd) ht hb' u.pos.2.1).1,h₁.pos⟩

def thinFee (U Y Z : ℝ) (δ s P : ℕ) :=
  U*(1/(δ:ℝ) + Real.sqrt s*(2*max Y Z)/P)

theorem Layer.recover (u : Layer q X P s R M D δ) (hb : b ∈ M.divisors)
    (hn : (dst D b X k).Nonempty) {H : ℝ} (hH : 0 ≤ H) :
    Real.sqrt b/R*(1+H/q) ≤ 1/(δ:ℝ)+Real.sqrt s*H/P := by
  obtain ⟨hs,hr,hδ⟩ := u.fibre hb hn
  obtain ⟨hq,hR,hn',hp⟩ := u.pos
  have he : (q:ℝ)*R = s*(P:ℝ) := by exact_mod_cast u.eqn
  have hb' : 1 ≤ (b:ℝ) := by exact_mod_cast Nat.pos_of_mem_divisors hb
  have h₀ : Real.sqrt b ≤ (b:ℝ) := (Real.sqrt_le_left (by positivity)).mpr (by nlinarith)
  have h₁ : 1 ≤ (s:ℝ) := by exact_mod_cast hn'
  rw [mul_add,mul_one]
  apply add_le_add
  · rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    exact (mul_le_mul_of_nonneg_right h₀ (by positivity)).trans (by exact_mod_cast hr)
  · rw [div_mul_div_comm,mul_comm (R:ℝ),he]
    exact div_le_div₀ (by positivity) (by gcongr) (by positivity) (le_mul_of_one_le_left (by positivity) h₁)

theorem Layer.all (u : Layer q X P s R M D δ) (C₀ : ℝ)
    (hc : 0 ≤ C) (hu : 0 ≤ U) (hy : 0 < Y) (hz : 0 < Z) (hx : 0 < X)
    (hv : ∀ d ∈ D, ‖v d‖ ≤ 1) (hw : ∀ l ∈ S, ‖w l‖ ≤ 1)
    (hd : ∀ d ∈ D, 0 < d ∧ (d:ℝ) ≤ 2*Z)
    (hs : ∀ l ∈ S, 0 < l ∧ (l:ℝ) ≤ 2*Y) :
    invoice q M X (oldFee C₀ R) (lsFee q C U D S v w X) ≤
     nOld M X * (C₀^2*(C*thinFee U Y Z δ s P)*base D Y) := by
  have hn : 0 ≤ C₀^2*(C*thinFee U Y Z δ s P)*base D Y := by
    unfold base thinFee; positivity
  apply invoice_le hx hn
  intro b hb a ha k _
  rcases (dst D b X k).eq_empty_or_nonempty with h|h
  · simpa [lsFee,lsPrice,h] using hn
  rw [old_pair u.pos.2.1,mul_assoc]
  apply (mul_le_mul_of_nonneg_left
    (scaled_sieve hc hu hy hz (Nat.pos_of_mem_divisors ha) q X b k hv hw hd hs) (by positivity)).trans
  have he := u.recover hb h (show 0 ≤ 2*max Y Z by positivity)
  have hb₀ : 0 ≤ base D Y := Real.sqrt_nonneg _
  unfold thinFee
  apply le_trans _ (le_of_eq (by ring : C₀^2*C*U*base D Y * (1/(δ:ℝ)+Real.sqrt s*(2*max Y Z)/P) = _))
  exact (le_of_eq (by ring : _ = C₀^2*C*U*base D Y * (Real.sqrt b/R*(1+2*max Y Z/q)))).trans
    (mul_le_mul_of_nonneg_left he (by positivity))

end Estimate
end MX19
