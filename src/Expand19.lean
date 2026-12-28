import Front19
open Finset
noncomputable section
namespace MX19
set_option autoImplicit false
set_option maxHeartbeats 2000000
open MX18
open scoped ContDiff

open MX
variable {C : Finset Four} {Q : Finset ℕ}

def hits (C : Finset Four) (q y : ℕ) :=
  (C.image inn).filter (fun i => times i % q = y%q)

def center (C : Finset Four) (q : ℕ) :=
  ∑ i ∈ C.image inn, if (times i).Coprime q then 1/(q.totient:ℝ) else 0

theorem err_hits (C : Finset Four) (q y : ℕ) :
    err C q y = ((hits C q y).card:ℝ) - center C q := by
  simp only [err,residue,sum_sub_distrib,center,hits,← sum_filter,
    sum_const,nsmul_eq_mul,mul_one]

def high (X q y : ℕ) (p : Test) :=
  ∑' h : ℤ, if h = 0 then (0:ℂ) else freqTerm p q (root X q y) h

def raw (h : Cover C Q) (p : Test) (X : ℕ) (f : ℕ → ℕ → ℂ) :=
  ∑ q ∈ h.qs, (h.ψ₀ q:ℂ) * ∑ y ∈ units q, high X q y p * f q y

def zeroMode (h : Cover C Q) (p : Test) :=
  ∑ q ∈ h.qs, (h.ψ₀ q:ℂ) * freqTerm p q 0 0 *
    ∑ y ∈ units q, (err C q y:ℂ)^2

def corrections (h : Cover C Q) (p : Test) (X : ℕ) :=
  raw h p X (fun q _ => (center C q:ℂ)^2) -
    2*raw h p X (fun q y => (center C q:ℂ) * (hits C q y).card)

theorem split_modes (h : Cover C Q) (p : Test) (X : ℕ)
    (hp : Smooth h p) :
    modes h p X = zeroMode h p + corrections h p X +
      raw h p X (fun q y => ((hits C q y).card:ℂ)^2) := by
  have hz (q : ℕ) (hq : q ∈ h.qs) (y : ℕ) :
      (∑' n : ℤ, freqTerm p q (root X q y) n) = freqTerm p q 0 0 + high X q y p := by
    let f := freqTerm p q (root X q y)
    let g := fun n : ℤ => if n = 0 then f n else 0
    have hq' := hp.1 q hq
    have hs : Summable f := (progression p
      (show 0 < (q:ℝ) by exact_mod_cast (show 0 < q by omega)) _).1
    have hg : Summable g := summable_of_ne_finset_zero (s:={0}) (by
      intro n hn
      simp at hn
      simp [g,hn])
    have ha : high X q y p = ∑' n, (f n-g n) := by
      apply tsum_congr
      intro n
      by_cases hn : n = 0 <;> simp [hn,g,f]
    have he : (∑' n, g n) = freqTerm p q 0 0 := by
      rw [tsum_eq_single 0]
      · simp [g,f,freqTerm]
      · intro n hn; simp [g,hn]
    rw [ha,hs.tsum_sub hg,he]
    change (∑' n, f n) = _
    ring
  unfold modes zeroMode corrections raw
  simp only [mul_sum,← sum_sub_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro q hq
  apply sum_congr rfl
  intro y _
  rw [hz q hq y,err_hits,Complex.ofReal_sub,Complex.ofReal_natCast]
  ring

theorem expand_hits (C : Finset Four) (q : ℕ) (f : ℕ → ℂ) :
    (∑ y ∈ units q, f y * ((hits C q y).card:ℂ)^2) =
    ∑ y ∈ units q, ∑ _i ∈ hits C q y, ∑ _j ∈ hits C q y, f y := by
  apply sum_congr rfl
  intro y _
  simp only [sum_const,nsmul_eq_mul]
  ring

def near (q R : ℕ) (i j : Two) :=
  times i ≤ times j+q*R ∧ times j ≤ times i+q*R
def paired (h : Cover C Q) (p : Test) (X : ℕ) (select : ℕ → Two → Two → Prop)
    [DecidableRel3 : ∀ q i j, Decidable (select q i j)] :=
  ∑ q ∈ h.qs, (h.ψ₀ q:ℂ) * ∑ y ∈ units q, ∑ i ∈ hits C q y, ∑ j ∈ hits C q y,
    if select q i j then high X q y p else 0

instance (q R : ℕ) (i j : Two) : Decidable (near q R i j) := by unfold near; infer_instance

theorem primary (h : Cover C Q) (p : Test) (X R : ℕ) (hp : Smooth h p) :
    modes h p X = zeroMode h p + corrections h p X +
      (paired h p X (fun q i j => near q R i j) +
       paired h p X (fun q i j => ¬near q R i j)) := by
  rw [split_modes h p X hp]
  congr 1
  unfold raw paired
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro q _
  rw [expand_hits C q (fun y => high X q y p),← mul_add]
  simp only [← sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro y _
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  by_cases hi : near q R i j <;> simp [hi]
end MX19
