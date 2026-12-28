import Before60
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
namespace Scene
variable (s : Scene) {b : Tuple}

theorem feasible (hb : b ∈ s.pool) {k : ℕ} (hk : k ∈ s.ks b)
    {n : ℤ} (hn : n ∈ s.prog b k) : b.compatible := by
  obtain ⟨⟨r,⟨j,l⟩,⟨c,d,u⟩,⟨e,f,v⟩⟩,hp,hb⟩ := mem_image.mp hb
  obtain ⟨hu,hv⟩ : b.u ∣ s.X ∧ b.v ∣ s.X := by
    subst b
    simp only [mem_product,side,mem_biUnion,mem_image,Prod.mk.injEq,Nat.mem_divisors] at hp
    dsimp only;grind
  obtain ⟨_,hc,hd⟩ := mem_filter.mp hk
  obtain ⟨-,ha,he⟩ := mem_filter.mp hn
  obtain ⟨hr,hX⟩ := Nat.coprime_mul_iff_right.mp hd
  have h₁ : k.Coprime b.T₁ := (hc.of_dvd_right (Nat.dvd_lcm_left ..)).mul_right (hX.of_dvd_right hu)
  have h₂ : k.Coprime b.T₂ := (hc.of_dvd_right (Nat.dvd_lcm_right ..)).mul_right (hX.of_dvd_right hv)
  have h : IsCoprime (k:ℤ) (b.r*((b.T₁:ℤ)*b.T₂)) := by
    rw [Int.isCoprime_iff_nat_coprime,Int.natAbs_mul,Int.natAbs_mul,
      Int.natAbs_natCast,Int.natAbs_natCast,Int.natAbs_natCast]
    exact hr.mul_right (h₁.mul_right h₂)
  obtain ⟨x,hx,y,hy⟩ := MX59.compatible h (dvd_mul_right ..) (dvd_mul_left ..) ha he
  exact ⟨x,b.T₂*y,hx,dvd_mul_right ..,by rw [←mul_assoc b.r _ y,←hy];ring⟩

def tile (b : Tuple) := ∑ x ∈ s.support b, s.cross b x
abbrev ordered (b : Tuple) := b.c ≤ b.e ∧ b.r.natAbs.Coprime b.P
theorem no_loss : s.expanded = ∑ b ∈ s.pool, if ordered b then s.tile b else 0 := by
  change (∑ b ∈ s.paths, s.tile b) = _
  rw [paths,sum_filter]
  apply sum_congr rfl
  intro b hb
  by_cases h : b.compatible
  · simp [ordered,h]
  have z : s.tile b = 0 := by
    apply sum_eq_zero;intro x _
    apply sum_eq_zero;intro k hk
    have e : s.prog b k = ∅ := eq_empty_iff_forall_notMem.mpr
      (fun _ hn => h (s.feasible hb hk hn))
    rw [e,sum_empty,mul_zero]
  simp [z]
end Scene
end MX60
