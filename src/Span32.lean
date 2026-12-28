import Block32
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


namespace Spec
open Set

open scoped Topology
attribute [local irreducible] code32 origin32 key32
variable {s : Seeds32} {Ω : Domains32} {N q R M f : ℕ} {h : Bool} {μ : Measure Domain32}

theorem pet_left32 (F G : Field31) (c : ℕ → ℂ)
    (i : ∀ d ∈ M.divisors, Integrable (integrand32 (dilate31 d F) G) μ) :
    pet32 μ (vector31 M.divisors c F) G =
    ∑ d ∈ M.divisors, c d * pet32 μ (dilate31 d F) G := by
  have e (z) : integrand32 (vector31 M.divisors c F) G z =
      ∑ d ∈ M.divisors, c d * integrand32 (dilate31 d F) G z := by
    simp only [integrand32,vector31,sum_mul,mul_assoc]
  unfold pet32
  simp_rw [e]
  rw [integral_finsetSum _ (fun d hd => (i d hd).const_mul _)]
  exact sum_congr rfl (fun _ _ => integral_const_mul _ _)

theorem transfer32 (sf : Squarefree (q*R)) (u : keep32 s q h f)
    (G : Field31)
    (int : ∀ d ∈ R.divisors,
      Integrable (integrand32 (dilate31 d ((s q h).F f)) G) μ)
    (zero : ∀ M, M ∣ R →
      pet32 μ (copy32 q R M ((s q h).L f) ((s q h).F f)) G = 0)
    (d : ℕ) (hd : d ∣ R) :
    pet32 μ (dilate31 d ((s q h).F f)) G = 0 := by
  have sq := sf.squarefree_of_dvd (dvd_mul_right q R)
  have sr := sf.squarefree_of_dvd (dvd_mul_left R q)
  refine total32 (Nat.pos_of_ne_zero sq.ne_zero) sr (good32 sf u)
    (fun b => pet32 μ (dilate31 b ((s q h).F f)) G) ?_ _ hd
  intro M hm
  have e := zero M hm
  rw [copy32,pet_left32 _ _ _ (fun b hb =>
    int b (Nat.mem_divisors.mpr ⟨(Nat.dvd_of_mem_divisors hb).trans hm,sr.ne_zero⟩))] at e
  exact e

abbrev CuspSpace32 := ℕ → Bool → ℕ → Set Field31
def rightWeight32 (s : Seeds32) (q : ℕ) (h : Bool) (k f : ℕ) :=
    keep32 s q h f ∧ (h=true → (s q h).k f = k)

/-- External newspace decomposition at the level of unorthogonalized
dilations. U is one weight space at a time; k is ignored for Maaß forms. -/
structure Span32 (s : Seeds32) (Ω : Domains32) (U : CuspSpace32) : Prop where
  integrable : ∀ N, Squarefree N → ∀ h k G, G ∈ U N h k →
    ∀ q, q ∣ N → ∀ f, rightWeight32 s q h k f → ∀ d ∈ (N/q).divisors,
      Integrable (integrand32 (dilate31 d ((s q h).F f)) G) (hyp32 (Ω N))
  dense : ∀ N, Squarefree N → ∀ h k G, G ∈ U N h k →
    (∀ q, q ∣ N → ∀ f, rightWeight32 s q h k f → ∀ d, d ∣ N/q →
      pet32 (hyp32 (Ω N)) (dilate31 d ((s q h).F f)) G = 0) →
    pet32 (hyp32 (Ω N)) G G = 0
  dilate : ∀ N, Squarefree N → ∀ h k q, q ∣ N → ∀ f, rightWeight32 s q h k f →
    ∀ d, d ∣ N/q → dilate31 d ((s q h).F f) ∈ U N h k
  linear : ∀ N h k, ∀ (t : Finset ℕ) (c : ℕ → ℂ) (F : ℕ → Field31),
    (∀ d ∈ t, F d ∈ U N h k) → (fun x y => ∑ d ∈ t, c d * F d x y) ∈ U N h k

variable {U : CuspSpace32} {k : ℕ}
def weight32 (s : Seeds32) (N : ℕ) (h : Bool) (k i : ℕ) :=
  s.live32 N h i ∧ (h=true → (s.basis32 N h).k i = k)

theorem inside32 (a : Span32 s Ω U) (sf : Squarefree N) {i : ℕ}
    (hi : weight32 s N h k i) : s.field32 N h i ∈ U N h k := by
  have hq := Nat.dvd_of_mem_divisors (mem_product.mp hi.1.1.1).1
  have hm := (Nat.dvd_div_iff_mul_dvd hq).mpr hi.1.1.2
  unfold Seeds32.field32 copy32 vector31
  exact a.linear _ _ _ _ _ (fun d => dilate31 d ((s (origin32 i).1 h).F (key32 i)))
    (fun d hd => a.dilate _ sf _ _ _ hq _ ⟨hi.1.2,hi.2⟩ d ((Nat.dvd_of_mem_divisors hd).trans hm))

theorem complete32 (a : Span32 s Ω U) (sf : Squarefree N) {G : Field31} (hg : G ∈ U N h k)
    (orth : ∀ i, weight32 s N h k i → pet32 (hyp32 (Ω N)) (s.field32 N h i) G = 0) :
    pet32 (hyp32 (Ω N)) G G = 0 := by
  apply a.dense _ sf _ _ _ hg
  intro q hq f hf
  have sr : Squarefree (q*(N/q)) := by rwa [Nat.mul_div_cancel' hq]
  apply transfer32 sr hf.1 _ (a.integrable N sf _ _ _ hg q hq f hf)
  intro M hm
  have dv : q*M ∣ N := (Nat.dvd_div_iff_mul_dvd hq).mp hm
  have ww : weight32 s N h k (code32 f q M) := by
    unfold weight32 Seeds32.live32
    change _ ∧ (h=true → (s (origin32 (code32 f q M)).1 h).k (key32 (code32 f q M)) = k)
    rw [origin_code32,key_code32]
    exact ⟨⟨⟨mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hq,sf.ne_zero⟩,Nat.mem_divisors.mpr
      ⟨(dvd_mul_left M q).trans dv,sf.ne_zero⟩⟩,dv⟩,hf.1⟩,hf.2⟩
  have e := orth _ ww
  unfold Seeds32.field32 at e
  rw [origin_code32,key_code32] at e
  exact e
end Spec

end Estimate
end MX19
