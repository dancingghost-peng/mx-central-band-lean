import Select31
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
/-- All levels in the same normalization, before selecting any height or sign. -/
structure Sources31 where
  atQ : ∀ q h, Modes31 q h
  new : ∀ q, Squarefree q → ∀ h, (atQ q h).NewData
  drappeau : ∀ α : ℝ, 0 < α → ∃ C : ℝ, ∀ q, Squarefree q →
    ∀ h, (atQ q h).D47 C α
  kuznetsov : ∀ q, Squarefree q → (atQ q false).BK314
  weil : Weil31
  zeta : ∃ Z, lower113 Z

namespace Sources31
variable (a : Sources31) {N : ℕ} {ε K : ℝ}

structure Budget (ε K : ℝ) : Prop where
  he : 0 < ε
  hk : 1 ≤ K
  tau : Tau31 ε K
  zeta : ∀ u, ‖recip u‖ ≤ K/2*(1+|u|)
  sieve : ∃ C : ℝ, C ≤ K ∧ ∀ q, Squarefree q → ∀ h, (a.atQ q h).D47 C (allowance ε)

theorem uniform31 (he : 0 < ε) : ∃ K, a.Budget ε K := by
  obtain ⟨D,hD,g⟩ := tau31_exists he
  obtain ⟨C,hC⟩ := a.drappeau (allowance ε) (by unfold allowance;positivity)
  obtain ⟨Z,hZ⟩ := a.zeta
  let K := max D (max C (2*Z))
  have u : D ≤ K := le_max_left ..
  have v : max C (2*Z) ≤ K := le_max_right ..
  exact ⟨K,he,hD.trans u,g _ u,zeta31 hZ ((le_max_right ..).trans v),C,
         (le_max_left ..).trans v,hC⟩

variable (b : a.Budget ε K) (sf : Squarefree N) (sg : ℤ)

def bare31 (q : ℕ) (hs : Squarefree q) (j : ℕ) (hol : Bool) : Bare q j hol ε K 1 where
  d := (a.new q hs hol).fourier b.tau (b.sieve.choose_spec.2 q hs hol) b.sieve.choose_spec.1 sg j
  parity i := if (a.atQ q hol).odd i then -1 else 1
  sign i _ := by split <;> simp
  weil := diagonal31 a.weil
  forward h := by
    subst hol
    exact (a.atQ q false).forward31 (a.new q hs false) (a.kuznetsov q hs)
      sg j (zero_le_one.trans b.hk) b.zeta

theorem old_good31 (i : Disc N) (k : ℕ)
    (hk : k ∈ (a.atQ (qNew i) i.2.2).shell sg i.1) (hs : Squarefree N) :
    Good31 (oldM i) ((a.atQ (qNew i) i.2.2).eig k) := by
  have hd : qNew i * oldM i ∣ N := i.2.1.property.2
  have hc := Nat.coprime_of_squarefree_mul (hs.squarefree_of_dvd hd)
  have hv := ((a.atQ (qNew i) i.2.2).shell_mem.mp hk)
  intro p hp
  have pr := Nat.prime_of_mem_primeFactors hp
  apply (a.new _ (hs.squarefree_of_dvd (q_dvd i)) _).localSat k hv.1 hv.2.1 p pr
  intro h
  exact pr.not_dvd_one (hc.gcd_eq_one ▸ Nat.dvd_gcd h (Nat.dvd_of_mem_primeFactors hp))

def build31 (sf : Squarefree N) : BasisPack N ε K 1 where
  hk := zero_le_one.trans b.hk
  he := b.he
  atLevel q h j hol := a.bare31 b sg q (sf.squarefree_of_dvd h) j hol
  old i := {
    xi k d := (xi31 ((a.atQ (qNew i) i.2.2).eig k) (oldM i) d:ℂ)
    coeff k hk d hd := by
      have hm : oldM i ∣ N := (dvd_mul_left _ (qNew i)).trans i.2.1.property.2
      rw [Complex.norm_real,Real.norm_eq_abs]
      exact xi31_price b.tau (sf.squarefree_of_dvd hm) (a.old_good31 sg i k hk sf) hd }
  zeta := b.zeta

def books31 (sf : Squarefree N) :=
  ((a.build31 b sg sf).attach stirling29 contours29).lib

theorem grades31 (hs : Squarefree N) : Graded (a.books31 b sg hs) := by
  intro i k hk
  exact ((a.atQ (qNew i) i.2.2).shell_mem.mp
    (show k ∈ (a.atQ (qNew i) i.2.2).shell sg i.1 from hk)).2.2.2

theorem absent31 (hs : Squarefree N) (i : Disc N) (hh : i.2.2 = true) :
    ((a.books31 b (-1) hs).level i).d.f.I = ∅ := by
  change (a.atQ (qNew i) i.2.2).shell (-1) i.1 = ∅
  rw [hh];exact Modes31.empty_hol _ _

end Sources31

end Spec

end Estimate
end MX19
