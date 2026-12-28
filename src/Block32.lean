import Index32
import Join32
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
attribute [local irreducible] origin32 key32 code32
abbrev Domains32 := ℕ → Set Domain32
def keep32 (s : Seeds32) (q : ℕ) (h : Bool) (f : ℕ) :=
    (s q h).live f ∧ (s q h).fresh f

/-- All integrals refer to one domain at each level. Cross-weight holomorphic
spaces are separate Hilbert summands. -/
structure Inner32 (s : Seeds32) (Ω : Domains32) : Prop where
  unit : ∀ q, Squarefree q → ∀ h f, keep32 s q h f →
    pet32 (hyp32 (Ω q)) ((s q h).F f) ((s q h).F f) = 1
  cover : ∀ q R, Squarefree (q*R) → ∀ h f, keep32 s q h f →
    pet32 (hyp32 (Ω (q*R))) ((s q h).F f) ((s q h).F f) =
      degree32 R * pet32 (hyp32 (Ω q)) ((s q h).F f) ((s q h).F f)
  hecke : ∀ q R, Squarefree (q*R) → ∀ h f, keep32 s q h f →
    Same32 (hyp32 (Ω (q*R))) R ((s q h).F f) ((s q h).L f)
  cross : ∀ N, Squarefree N → ∀ q l, q ∣ N → l ∣ N → ∀ h f g,
    keep32 s q h f → keep32 s l h g → (h=true → (s q h).k f = (s l h).k g) →
    (q,f) ≠ (l,g) → Separate32 (hyp32 (Ω N)) (N/q) (N/l) ((s q h).F f) ((s l h).F g)

variable {s : Seeds32} {Ω : Domains32} {N q R M L f g : ℕ} {h : Bool}
theorem good32 (sf : Squarefree (q*R)) (a : keep32 s q h f) :
    Good31 R ((s q h).L f) := by
  have hc := Nat.coprime_of_squarefree_mul sf
  intro p hp
  have pr := Nat.prime_of_mem_primeFactors hp
  apply ((s q h).euler f a.1 a.2).good_prime31 p pr
  intro hv
  exact pr.not_dvd_one (hc.gcd_eq_one ▸ Nat.dvd_gcd hv (Nat.dvd_of_mem_primeFactors hp))

theorem block32 (a : Inner32 s Ω) (sf : Squarefree (q*R)) (u : keep32 s q h f)
    (hm : M ∣ R) (hl : L ∣ R) :
    pet32 (hyp32 (Ω (q*R)))
      (copy32 q R M ((s q h).L f) ((s q h).F f))
      (copy32 q R L ((s q h).L f) ((s q h).F f)) = if M=L then 1 else 0 := by
  have sq := sf.squarefree_of_dvd (dvd_mul_right q R)
  have sr := sf.squarefree_of_dvd (dvd_mul_left R q)
  exact pet_ortho32 (Nat.pos_of_ne_zero sq.ne_zero) sr (good32 sf u)
    (raw32 sf (a.unit _ sq _ _ u) (a.cover _ _ sf _ _ u) (a.hecke _ _ sf _ _ u)) hm hl

theorem pair32 (a : Inner32 s Ω) (sf : Squarefree N) {l : ℕ}
    (dq : q ∣ N) (dl : l ∣ N)
    (u : keep32 s q h f) (v : keep32 s l h g)
    (w : h=true → (s q h).k f = (s l h).k g)
    (hm : M ∣ N/q) (hl : L ∣ N/l) :
    pet32 (hyp32 (Ω N))
      (copy32 q (N/q) M ((s q h).L f) ((s q h).F f))
      (copy32 l (N/l) L ((s l h).L g) ((s l h).F g)) =
     if (f,q,M)=(g,l,L) then 1 else 0 := by
  by_cases he : (q,f) = (l,g)
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    have hs : Squarefree (q*(N/q)) := by rwa [Nat.mul_div_cancel' dq]
    have b := block32 a hs u hm hl
    rw [Nat.mul_div_cancel' dq] at b
    simpa using b
  · have e : (f,q,M) ≠ (g,l,L) := by
      intro ee
      obtain ⟨rfl,ek⟩ := Prod.mk.inj ee
      exact he (by rw [(Prod.mk.inj ek).1])
    rw [if_neg e]
    exact distinct32 (sf.squarefree_of_dvd (Nat.div_dvd_of_dvd dq))
      (sf.squarefree_of_dvd (Nat.div_dvd_of_dvd dl)) hm hl (a.cross _ sf _ _ dq dl _ _ _ u v w he)

theorem real_ortho32 (a : Inner32 s Ω) (sf : Squarefree N) {i j : ℕ}
    (hi : s.live32 N h i) (hj : s.live32 N h j)
    (w : h=true → (s.basis32 N h).k i = (s.basis32 N h).k j) :
    pet32 (hyp32 (Ω N)) (s.field32 N h i) (s.field32 N h j) =
      if i=j then 1 else 0 := by
  have e : (key32 i,(origin32 i).1,(origin32 i).2) =
      (key32 j,(origin32 j).1,(origin32 j).2) ↔ i=j := by
    refine ⟨fun he => ?_,by rintro rfl;rfl⟩
    have t := congrArg (fun p => code32 p.1 p.2.1 p.2.2) he
    simpa using t
  rw [← if_congr e rfl rfl]
  have ni := Nat.dvd_of_mem_divisors (mem_product.mp hi.1.1).1
  have nj := Nat.dvd_of_mem_divisors (mem_product.mp hj.1.1).1
  exact pair32 a sf ni nj hi.2 hj.2 w
    ((Nat.dvd_div_iff_mul_dvd ni).mpr hi.1.2) ((Nat.dvd_div_iff_mul_dvd nj).mpr hj.1.2)
end Spec

end Estimate
end MX19
