import Marks60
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

variable (s : Scene) {p : Seed} {a : Arm × Arm}
def baseK (p : Seed) := s.K.span.filter fun k =>
  k.Coprime p.2.2.1 ∧ k.Coprime p.2.2.2 ∧ k.Coprime (p.1.natAbs*s.X)

theorem sameK (h : a ∈ s.marks p) : s.ks (marked p a)=s.baseK p := by
  obtain ⟨hd,hf⟩ := mem_product.mp h
  have h₁ := (Nat.mem_divisors.mp (mem_product.mp hd).1).1
  have h₂ := (Nat.mem_divisors.mp (mem_product.mp hf).1).1
  apply Finset.ext;intro k
  rw [ks,baseK,mem_filter,mem_filter]
  simp only [marked,Tuple.B]
  constructor
  · rintro ⟨hk,hc,hx⟩
    exact ⟨hk,hc.of_dvd_right ((dvd_mul_right ..).trans (Nat.dvd_lcm_left ..)),
      hc.of_dvd_right ((dvd_mul_right ..).trans (Nat.dvd_lcm_right ..)),hx⟩
  · rintro ⟨hk,hc,he,hx⟩
    exact ⟨hk,((hc.mul_right (hc.of_dvd_right h₁)).mul_right
      (he.mul_right (he.of_dvd_right h₂))).of_dvd_right (Nat.lcm_dvd_mul ..),hx⟩
end Scene
end MX60
