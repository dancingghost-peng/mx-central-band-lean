import Lift67
open Finset Filter
noncomputable section
namespace MX67
open MX MX19 MX58 MX19.Estimate MX19.Estimate.Spec
open scoped FourierTransform Classical
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 15000
variable {p c z t B W m n : ℕ} {a b sg : ℤ}

theorem no_loss (_hp : p.Prime) (hB : B.Coprime (p*c)) (hs : sg=1 ∨ sg= -1) :
    (p:ℤ) ∣ sg*m*Nat.gcdA B (p*c) ↔ p ∣ m := by
  constructor
  · intro hd
    have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hd
    push_cast at h
    have hm := congrArg (fun y : ZMod p => y*B) h
    rw [zero_mul,mul_assoc,mul_comm _ (B:ZMod p),inverse hB (dvd_mul_right p c),mul_one] at hm
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    rcases hs with rfl|rfl <;> simpa using hm
  · intro hd
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (by exact_mod_cast hd) _) _

theorem kreis_lift (hp : p.Prime) (hc : 0 < c) (hB : B.Coprime (p*c))
    (hs : sg=1 ∨ sg= -1) (m n : ℕ) :
    kreis B (p*c) sg m (p*n) =
      (if p ∣ m then (p:ℂ)*kreis B c sg (m/p) n else 0) -
      (if c.Coprime p then kreis (p*B) c sg m n else 0) := by
  unfold kreis
  rw [Nat.cast_mul,local_kl hp hc]
  simp only [no_loss (m:=m) hp hB hs]
  have hb := hB.of_dvd_right (dvd_mul_left c p)
  have e' := inverse hB (dvd_mul_left c p)
  congr 1
  · split
    next hd =>
      congr 1
      apply kl_eq hc
      have ee : sg*m*Nat.gcdA B (p*c)/(p:ℤ) = sg*(↑(m/p):ℤ)*Nat.gcdA B (p*c) := by
        have eu : (m:ℤ) = (p:ℤ)*↑(m/p) := by exact_mod_cast (Nat.mul_div_cancel' hd).symm
        rw [eu,show sg*((p:ℤ)*↑(m/p))*Nat.gcdA B (p*c) =
          p*(sg*↑(m/p)*Nat.gcdA B (p*c)) by ring,mul_comm (p:ℤ),Int.mul_ediv_cancel _ (by exact_mod_cast hp.ne_zero)]
      rw [ee]
      push_cast
      rw [uniq e' (inverse hb (dvd_refl c))]
    next => rfl
  · split
    next h =>
      apply kl_eq hc
      push_cast
      have h₁ := inverse (Nat.coprime_mul_iff_left.mpr ⟨h.symm,hb⟩) (dvd_refl c)
      rw [Nat.cast_mul] at h₁
      have h₂ : ((p:ZMod c)*B)*(Nat.gcdA B (p*c)*Nat.gcdA p c) = 1 := by
        rw [show ((p:ZMod c)*B)*(Nat.gcdA B (p*c)*Nat.gcdA p c) =
          ((B:ZMod c)*Nat.gcdA B (p*c))*(p*Nat.gcdA p c) by ring,e',
          inverse h.symm (dvd_refl c),one_mul]
      rw [mul_assoc _ (↑(Nat.gcdA B (p*c)) : ZMod c),uniq h₂ h₁]
    next => rfl

end MX67
