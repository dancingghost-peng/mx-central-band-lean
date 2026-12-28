import Fiber55
import Mathlib.Data.Fin.Tuple.Sort
open Finset Filter
noncomputable section
namespace MX55
open MX MX19 MX19.Estimate MX48 MX49 MX50 MX53 MX54
open scoped FourierTransform ContDiff Classical
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000
open Real
variable {H W X i d t n : ℕ} {hw : 0 < W} {Q : Finset ℕ} {b : ℝ}

variable {x : Four}
def perm55 (x : Four) := Tuple.sort (fun i => MX48.slope x (vec x i))
def sorted55 (x : Four) := undo (perm55 x) x
theorem perm_prod (x : Four) : (sorted55 x).prod = x.prod := preserve .. 
theorem ordered (x : Four) :
    let y := sorted55 x
    MX48.slope y y.u ≤ MX48.slope y y.j ∧ MX48.slope y y.j ≤ MX48.slope y y.k ∧
      MX48.slope y y.k ≤ MX48.slope y y.v := by
  have h := Tuple.monotone_sort (fun i => MX48.slope x (vec x i))
  dsimp only [MX48.slope]
  rw [perm_prod]
  exact ⟨h (show (0:Fin 4) ≤ 1 by decide),h (show (1:Fin 4) ≤ 2 by decide),
    h (show (2:Fin 4) ≤ 3 by decide)⟩

theorem sorted_tile (hx : x ∈ full H n) :
    sorted55 x ∈ tile H (oriented (key x) (perm55 x).symm) := by
  obtain ⟨_,a,b,c,d⟩ := mem_full.mp hx
  have hr (i : Fin 4) : Rough (cut H) (vec x i) := by
    fin_cases i
    · exact a
    · exact b
    · exact c
    · exact d
  let D := oriented (key x) (perm55 x).symm
  have on (j : Fin 4) : vec x (perm55 x j) ∈ roughAxis H (2^(D j)) (2*2^(D j)) := by
    simp only [D,oriented,Function.comp_apply,Equiv.symm_symm,key]
    have hu := hr (perm55 x j)
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨Nat.pow_log_le_self 2 (by have := hu.1;omega),
      by rw [← pow_succ']; exact Nat.lt_pow_succ_log_self (by decide : 1 < 2) _⟩,hu⟩
  exact tile_mem.mpr ⟨⟨on 0,on 3⟩,on 2,on 1⟩

theorem slope_low (hs : 1 < x.prod) (ht : x.prod ≤ H) (hu : Rough (cut H) x.u) :
    13/100 ≤ MX48.slope x x.u := by
  have hp : (1:ℝ) < x.prod := by exact_mod_cast hs
  have hh : (0:ℝ) < H := by exact_mod_cast (show 0 < H by omega)
  have ha := hu.1
  obtain ⟨p,pp,hd⟩ := Nat.exists_prime_and_dvd (show x.u ≠ 1 by omega)
  have he : (H:ℝ)^(13/100:ℝ) ≤ x.u :=
    (hu.2 p (Nat.mem_primeFactors.mpr ⟨pp,hd,by omega⟩)).le.trans
      (by exact_mod_cast Nat.le_of_dvd (by omega : 0 < x.u) hd)
  have hv := log_le_log (by positivity) he
  rw [log_rpow hh] at hv
  rw [MX48.slope,le_div_iff₀ (log_pos hp)]
  apply le_trans _ hv
  exact mul_le_mul_of_nonneg_left (log_le_log (by linarith) (by exact_mod_cast ht)) (by norm_num)

theorem slopes {e : Ax} (ht : x.prod ≤ H) (hx : x ∈ tile H e) :
    MX48.slope x x.u + MX48.slope x x.j + MX48.slope x x.k + MX48.slope x x.v = 1 ∧
    13/100 ≤ MX48.slope x x.u := by
  obtain ⟨⟨u,v⟩,k,j⟩ := tile_mem.mp hx
  have hu := (mem_filter.mp u).2.1
  have hv := (mem_filter.mp v).2.1
  have hk := (mem_filter.mp k).2.1
  have hj := (mem_filter.mp j).2.1
  have hs : 1 < x.prod := one_lt_mul_of_lt_of_le (one_lt_mul_of_lt_of_le hk hj.le)
    (one_lt_mul_of_lt_of_le hu hv.le).le
  refine ⟨?_,slope_low hs ht (mem_filter.mp u).2⟩
  have hp := log_pos (show (1:ℝ) < x.prod by exact_mod_cast hs)
  unfold MX48.slope
  rw [←add_div,←add_div,←add_div,div_eq_iff hp.ne',one_mul,Four.prod]
  simp only [Nat.cast_mul]
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity)]
  ring

end MX55
