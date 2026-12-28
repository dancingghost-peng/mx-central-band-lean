import List31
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
def window31 (N : ℝ) : Finset ℕ := Finset.Ioc ⌊N⌋₊ ⌊2*N⌋₊

theorem window31_mem {N : ℝ} {n : ℕ} (h : 1/2 ≤ N) :
    n ∈ window31 N ↔ N < n ∧ (n:ℝ) ≤ 2*N := by
  have a : 0 ≤ N := by linarith
  rw [window31,Finset.mem_Ioc,Nat.floor_lt a,Nat.le_floor_iff (by positivity)]

namespace Modes31
variable {q : ℕ} {hol : Bool} (a : Modes31 q hol)

/-- Full, uncut, one-cusp input (4.23) or (4.24), for a real height U.
The norm is taken on the entire half-open interval. -/
def D47 (C α : ℝ) : Prop :=
  ∀ U N : ℝ, 1 ≤ U → 1/2 ≤ N → ∀ b : ℕ → ℂ,
    ∑ i ∈ a.capSet U, drWeight hol (a.k i) (a.ν i) *
       ‖∑ n ∈ window31 N, b n * (Real.sqrt n:ℂ) * a.dr i n‖^2 ≤
    C * (U^2 + N^(1+α)/q) * ∑ n ∈ window31 N, ‖b n‖^2

theorem restrict47 {C K ε : ℝ} (d : a.D47 C (allowance ε)) (ck : C ≤ K)
    (j : ℕ) (s : Finset ℕ) (v : ℕ → ℂ) (N : ℝ) (hn : 1/2 ≤ N)
    (h : ∀ n ∈ s, N < n ∧ (n:ℝ) ≤ 2*N) :
    ∑ i ∈ a.capSet (4*2^j), drWeight hol (a.k i) (a.ν i) *
       ‖∑ n ∈ s, v n * (Real.sqrt n:ℂ) * a.dr i n‖^2 ≤
    K * ((4*(2:ℝ)^j)^2 + N^(1+allowance ε)/q) * ∑ n ∈ s, ‖v n‖^2 := by
  let b := fun n => if n ∈ s then v n else 0
  have sub : s ⊆ window31 N := fun n h' => (window31_mem hn).mpr (h n h')
  have eq (i : ℕ) : (∑ n ∈ window31 N, b n * (Real.sqrt n:ℂ) * a.dr i n) =
      ∑ n ∈ s, v n * (Real.sqrt n:ℂ) * a.dr i n := by
    rw [← Finset.sum_subset sub (f:=fun n => b n * (Real.sqrt n:ℂ) * a.dr i n)
      (by intro n _ hu;simp [b,hu])]
    exact sum_congr rfl (fun n hn' => by simp [b,hn'])
  have sq : (∑ n ∈ window31 N, ‖b n‖^2) = ∑ n ∈ s, ‖v n‖^2 := by
    rw [← Finset.sum_subset sub (f:=fun n => ‖b n‖^2) (by intro n _ hu;simp [b,hu])]
    exact sum_congr rfl (fun n hn' => by simp [b,hn'])
  have D := d (4*2^j) N (shellT j) hn b
  simp_rw [eq,sq] at D
  have hn' : 0 < N := by linarith
  apply D.trans
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ck (by positivity)) (by positivity)
end Modes31

def hecke31 (q : ℕ) (L : ℕ → ℝ) :=
  ∀ d n : ℕ, 0 < d → 0 < n →
    L d*L n = ∑ c ∈ (d.gcd n).divisors.filter (fun c => c.Coprime q), L (d/c*(n/c))

theorem toForward31 {q : ℕ} {L : ℕ → ℝ} (h : hecke31 q L) : Forward q L := by
  intro d n hd hn
  have eq : (d.gcd n).divisors.filter (fun c => c.Coprime q) =
      (d.divisors.filter (fun c => c.Coprime q)).filter (fun c => c ∣ n) := by
    ext c
    simp only [mem_filter,Nat.mem_divisors,Nat.dvd_gcd_iff,ne_eq,hd.ne',(Nat.gcd_pos_of_pos_left n hd).ne']
    tauto
  rw [← Finset.sum_filter,← eq,← Complex.ofReal_mul,h d n hd hn,Complex.ofReal_sum]

theorem basic31 {ε K : ℝ} (t : Tau31 ε K) {n : ℕ} (h : 0 < n) :
    (n.divisors.card:ℝ) ≤ price K ε n := by
  have hs : (1:ℝ) ≤ n.divisors.card := by
    exact_mod_cast (Finset.card_pos.mpr ⟨n,Nat.mem_divisors.mpr ⟨dvd_refl _,h.ne'⟩⟩)
  apply le_trans _ (t n h)
  simpa using (pow_le_pow_right₀ hs (show 1 ≤ 5 by decide))

namespace Modes31
variable {q : ℕ} {hol : Bool} (a : Modes31 q hol)

/-- Newform identities at the original level. No shell or averaging. -/
structure NewData : Prop where
  one : ∀ i, a.live i → a.fresh i → a.eig i 1 = 1
  modes : ∀ i, a.live i → a.fresh i → ∀ n, 0 < n →
    a.mode i n = a.mode i 1 * (a.eig i n:ℂ)
  relation : ∀ i, a.live i → a.fresh i → hecke31 q (a.eig i)
  localSat : ∀ i, a.live i → a.fresh i → ∀ p : ℕ, p.Prime → ¬ p ∣ q →
    unram31 p (a.eig i p)
  point : ∀ i, a.live i → a.fresh i → ∀ n, 0 < n →
    |a.eig i n| ≤ n.divisors.card * amp n hol

variable {a} (h : a.NewData)

def NewData.forms (sg : ℤ) (j : ℕ) : Forms q where
  I := a.shell sg j
  a i := a.rho i 1
  eig := a.eig
  hecke i hi := toForward31 (h.relation i (a.shell_mem.mp hi).1 (a.shell_mem.mp hi).2.1)

include h in
theorem NewData.coeff {i n : ℕ} (hl : a.live i) (hf : a.fresh i) (hn : 0 < n) :
    a.rho i 1 * (a.eig i n:ℂ) = a.rho i n := by
  simp only [rho,if_pos hl,h.modes i hl hf n hn]
  ring

include h in
theorem NewData.expand {j i n : ℕ} (hi : i ∈ a.capSet (4*2^j)) (hf : a.fresh i)
    (hn : 0 < n) :
    (Real.sqrt (bkBase hol (a.k i) (a.ν i)):ℂ) * (a.rho i 1 * (a.eig i n:ℂ)) =
      (Real.sqrt (drBase hol):ℂ) * ((Real.sqrt n:ℂ)*a.dr i n) := by
  have hl := (a.cap_mem.mp hi).1
  have hp := (scales (a.in_band hi)).1
  have ha := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hp).ne'
  have hdr : 0 < drBase hol := by unfold drBase;split <;> positivity
  have hb := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hdr).ne'
  have hc := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr
    (show (0:ℝ) < n by exact_mod_cast hn)).ne'
  rw [h.coeff hl hf hn,rho,if_pos hl,dr]
  field_simp

def NewData.fourier {C K ε : ℝ} (tk : Tau31 ε K) (s : a.D47 C (allowance ε))
    (ck : C ≤ K) (sg : ℤ) (j : ℕ) : FourierBasis q j hol K ε where
  f := h.forms sg j
  first i hi := h.one i (a.shell_mem.mp hi).1 (a.shell_mem.mp hi).2.1
  k := a.k
  ν := a.ν
  I := a.capSet (4*2^j)
  inc := filter_subset _ _
  params _ hi := a.in_band hi
  r := a.dr
  expansion _ hi _ hn := h.expand (mem_filter.mp hi).1 (a.shell_mem.mp hi).2.1 hn
  bound i hi n hn := (h.point i (a.shell_mem.mp hi).1 (a.shell_mem.mp hi).2.1 n hn).trans
    (mul_le_mul_of_nonneg_right (basic31 tk hn) (by unfold amp ram;split <;> positivity))
  prop47 := a.restrict47 s ck j

end Modes31
end Spec

end Estimate
end MX19
