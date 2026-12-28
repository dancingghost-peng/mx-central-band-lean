import Local67
open Finset Filter
noncomputable section
namespace MX67
open MX MX19 MX58 MX19.Estimate MX19.Estimate.Spec
open scoped FourierTransform Classical
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 15000
variable {p c z t B W m n : ℕ} {a b sg : ℤ}

theorem by_lift (hc : 0 < c) (p : ℕ) (f : ℕ → ℂ) :
    ∑ z ∈ lifts p c, f z = ∑ t ∈ unitsK c, ∑ i ∈ range p, f (t+c*i) := by
  rw [← sum_product']
  symm
  apply sum_bij' (fun x _ => x.1+c*x.2) (fun z _ => (z%c,z/c))
  · rintro ⟨t,i⟩ h
    obtain ⟨ht,hi⟩ := mem_product.mp h
    obtain ⟨hl,ht⟩ := mem_filter.mp ht
    have hm := mem_range.mp hl
    have hi' := Nat.mul_le_mul_left c (mem_range.mp hi : i+1 ≤ p)
    rw [Nat.mul_succ,mul_comm c p] at hi'
    exact mem_filter.mpr ⟨mem_range.mpr (by dsimp;omega),
      (cpmod _ c).mp (by rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hm];exact ht)⟩
  · intro z hz
    obtain ⟨hl,ht⟩ := mem_filter.mp hz
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hc),
      (cpmod _ _).mpr ht⟩,mem_range.mpr ((Nat.div_lt_iff_lt_mul hc).mpr (mem_range.mp hl))⟩
  · rintro ⟨t,i⟩ h
    have ht := mem_range.mp (mem_filter.mp (mem_product.mp h).1).1
    simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ht,Nat.add_mul_div_left _ _ hc,
      Nat.div_eq_of_lt ht,zero_add]
  · intro z _
    exact Nat.mod_add_div _ _
  · intros; rfl

theorem full (hp : p.Prime) (hc : 0 < c) (a b : ℤ) :
    (∑ z ∈ lifts p c, term p c a b z) =
    if (p:ℤ) ∣ a then (p:ℂ)*signedKl (a/p) b c else 0 := by
  rw [by_lift hc]
  have aux (t : ℕ) (ht : t ∈ unitsK c) :
      ∑ i ∈ range p, term p c a b (t+c*i) =
        e (p*c) (a*t+p*(b*Nat.gcdA t c)) * (if (p:ℤ) ∣ a then (p:ℂ) else 0) := by
    have he := MX50.char_sum a hp.pos
    simp only [show p ∣ a.natAbs ↔ (p:ℤ) ∣ a by
      simpa using (Int.natAbs_dvd_natAbs (a:=(p:ℤ)) (b:=a))] at he
    rw [←he,mul_sum]
    apply sum_congr rfl
    intro i _
    unfold term e
    rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp ht).1),
      ←Circle.coe_mul,← AddChar.map_add_eq_mul]
    congr 2
    have := hp.pos
    push_cast
    field_simp
    <;> ring
  rw [sum_congr rfl aux]
  split
  next ha =>
    rw [as_sum,mul_sum]
    apply sum_congr rfl
    intro t _
    rw [mul_comm _ (p:ℂ),show a*t+p*(b*Nat.gcdA t c) =
      p*((a/p)*t+b*Nat.gcdA t c) by rw [mul_add,←mul_assoc (p:ℤ) (a/p),Int.mul_ediv_cancel' ha],
      e_lift hp.pos]
  next => simp

theorem local_kl (hp : p.Prime) (hc : 0 < c) (a b : ℤ) :
    signedKl a (p*b) (p*c) =
      (if (p:ℤ) ∣ a then (p:ℂ)*signedKl (a/p) b c else 0) -
      (if c.Coprime p then signedKl (a*Nat.gcdA p c) b c else 0) := by
  rw [←good hp hc,←bad hp hc,←full hp hc,eq_sub_iff_add_eq,add_comm]
  exact sum_filter_add_sum_filter_not _ _ _

end MX67
