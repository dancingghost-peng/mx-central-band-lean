import Prefix89
import Scale89
open Finset Filter Real
noncomputable section
namespace MX89
open MX MX19 MX48 MX53
open scoped Classical Topology
set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 16000
variable {H X q t l n d m p v i j r k N : ℕ} {Q S : Finset ℕ} {B Z : ℝ}

open ArithmeticFunction
open MX88 (normQ)
def weights89 (H j : ℕ) (n : ℕ) := bj (Zed H) j n
def free (j : ℕ) (n : ℕ) := dz j n
def smallPart (H j : ℕ) := piece (weights89 H j) (free j) (D0 H)
def discarded (H j : ℕ) (n : ℕ) :=
  MX86.divRough (Zed H) j n - smallPart H j n

theorem full (H j n : ℕ) :
    MX86.divRough (Zed H) j n =
      ∑ d ∈ n.divisors, weights89 H j d * free j (n/d) := by
  rw [expand,mul_apply,Nat.sum_divisorsAntidiagonal (fun x y => bj (Zed H) j x * dz j y)]
  rfl

theorem tail_zero (hu : n ≤ H/2) (h : n ∉ tailSet H) (hn : 0 < n) :
    discarded H j n = 0 := by
  rw [discarded,full,smallPart,piece,sub_eq_zero]
  symm
  apply sum_subset (filter_subset ..)
  intro d hd hv
  by_cases hb : weights89 H j d = 0
  · simp [hb]
  exact (h (mem_filter.mpr ⟨mem_Icc.mpr ⟨hn,hu⟩,d,
    mem_filter.mpr ⟨mem_filter.mpr ⟨hd,supported hb⟩,
      lt_of_not_ge (fun h => hv (mem_filter.mpr ⟨hd,h⟩))⟩⟩)).elim

theorem major_three (hj : 1 ≤ j) (hj' : j ≤ 3) (hn : 0<n) :
    dz j n ≤ tau n^2 := by
  cases j with
  | zero => omega
  | succ j => exact (dz_bound j hn).trans (pow_le_pow_right₀ (tau_one hn) (by omega))

theorem tailMajor (hj : 1 ≤ j) (hj' : j ≤ 3) (hn : 0<n) :
    |discarded H j n| ≤ tau n^5 := by
  have hp := tn n
  rw [discarded,full,smallPart,piece]
  let F := fun d => weights89 H j d * free j (n/d)
  have e := sum_filter_add_sum_filter_not n.divisors (fun d => d ≤ D0 H) F
  change |(∑ d ∈ n.divisors, F d) - ∑ d ∈ n.divisors.filter (· ≤ D0 H), F d| ≤ _
  rw [←e,add_sub_cancel_left]
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => abs_nonneg _))
  have h (d : ℕ) (hd : d ∣ n) := (major_three hj hj' (Nat.pos_of_dvd_of_pos hd hn)).trans
    (pow_le_pow_left₀ (tn _) (tau_mono hd hn) 2)
  calc
    _ ≤ ∑ _d ∈ n.divisors, tau n^2 * tau n^2 := by
      apply sum_le_sum
      intro d hd
      have hd' := Nat.dvd_of_mem_divisors hd
      unfold F weights89 free
      rw [abs_mul,abs_of_nonneg (dz_pos _ _)]
      exact mul_le_mul ((major _ _ _).trans (h d hd')) (h _ (Nat.div_dvd_of_dvd hd'))
        (dz_pos _ _) (sq_nonneg _)
    _ = _ := by rw [sum_const,nsmul_eq_mul];change tau n * _ = _;ring

def TC := Sfee 5 (2*MX87.rcost 1)
theorem tail_price (a : Scale H) (hx : H ≤ X) (hu : X < 2*H)
    (ht : t ≤ H/2) (hq : Q ⊆ Icc 1 H) (hj : 1≤j) (hj' : j≤3) :
    normQ Q (fun q => raw H X t q (discarded H j)) ≤ TC * fee H := by
  let A := (Ioc (Labels.lower H) t).filter (· ∈ tailSet H)
  have hs : A ⊆ tailSet H := fun n hn => (mem_filter.mp hn).2
  have hc := sparse a.room hx hu (S:=tailSet H) (filter_subset _ _) 5 (tail_count a)
  refine (price_of a.room hx ht hq _).trans ?_
  apply le_trans (b:=∑ n ∈ A, |discarded H j n| * price H X n)
  · apply le_of_eq
    symm
    apply sum_subset (filter_subset ..)
    intro n hn h
    obtain ⟨l,u⟩ := mem_Ioc.mp hn
    have hh : n ∉ tailSet H := fun g => h (mem_filter.mpr ⟨hn,g⟩)
    simp [tail_zero (j:=j) (u.trans ht) hh (by omega)]
  have hn (n : ℕ) : 0 ≤ price H X n := add_nonneg (tn _) (by positivity)
  apply le_trans _ hc
  unfold bill
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg hs fun n _ _ => mul_nonneg (pow_nonneg (tn _) _) (hn n))
  apply sum_le_sum
  intro n h
  exact mul_le_mul_of_nonneg_right (tailMajor hj hj' (mem_Icc.mp (mem_filter.mp (hs h)).1).1) (hn n)

def freeBill (H j : ℕ) (Q : Finset ℕ) (M : ℕ → ℕ → ℝ) :=
  ∑ d ∈ Icc 1 (D0 H), |weights89 H j d| * (4 * ∑ q ∈ Q, MX88.envelope (free j) M (H/d) q)

theorem via88 (a : Scale H) (hx : H ≤ X) (hu : X < 2*H)
    (ht : t ≤ H/2) (hl : Labels.lower H ≤ t) (hq : Q ⊆ moduli H X B)
    (hj : 1≤j) (hj' : j≤3) (M : ℕ → ℕ → ℝ) :
    normQ Q (fun q => MX86.test H X t q (MX86.divRough (Zed H) j)) ≤
      freeBill H j Q M + TC * fee H := by
  have e (q : ℕ) : MX86.test H X t q (MX86.divRough (Zed H) j) -
      raw H X t q (smallPart H j) = raw H X t q (discarded H j) := by
    rw [actual]
    simp only [raw,discarded,sub_mul,sum_sub_distrib]
  refine (add_norm Q _ (fun q => raw H X t q (smallPart H j))).trans ?_
  simp only [e]
  refine add_le_add ?_ (tail_price a hx hu ht (hq.trans (MX55.small_moduli ..)) hj hj')
  simp only [smallPart,piece_eq _ _ _ _ _ _ hl]
  exact MX88.truncated _ _ M X _ (fun q h => ⟨moduli_gt H X B _ (hq h),
    (mem_filter.mp (hq h)).2.2.1⟩) (ht.trans (Nat.div_le_self ..)) (hl.trans (ht.trans (Nat.div_le_self ..)))
end MX89
