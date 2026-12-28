import Split49
import Mother49
import Recover48
open Finset Filter
noncomputable section
namespace MX49
open MX MX19 MX18 MX48
open scoped Classical ContDiff
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
variable {H i X R U j v : ℕ} {r : ℤ} {e : ℤ × ℕ}

structure Tile (H i X R U j v : ℕ) (r : ℤ) (e : ℤ × ℕ) : Prop extends Pair H i X R U j v r where
  mem : e ∈ tags U j v

def dets (U j v : ℕ) (e : ℤ × ℕ) := (shell U j v e).image (fun x => (Δ j v x).natAbs)
def pick (U j v : ℕ) (e : ℤ × ℕ) (l : ℕ) : ℤ × ℤ :=
  if h : l ∈ dets U j v e then (mem_image.mp h).choose else (0,0)
theorem picks {l : ℕ} (h : l ∈ dets U j v e) :
    pick U j v e l ∈ shell U j v e ∧ (Δ j v (pick U j v e l)).natAbs = l := by
  rw [pick,dif_pos h]
  exact (mem_image.mp h).choose_spec
theorem signed {x : ℤ × ℤ} (hx : x ∈ shell U j v e) :
    Δ j v x = -e.1*((Δ j v x).natAbs:ℤ) := by
  have he := (mem_filter.mp hx).2
  subst e
  simp only [label]
  split <;> simp only [neg_neg,one_mul,neg_mul] <;> omega

namespace Tile
variable (a : Tile H i X R U j v r e)
include a
theorem sign : e.1 = 1 ∨ e.1 = -1 := by
  obtain ⟨x,_,he⟩ := mem_image.mp a.mem
  subst e
  simp only [label]
  split <;> simp
theorem positive : 1 < j*v := one_lt_mul_of_lt_of_le a.left.big a.right.big.le
theorem bounds {l : ℕ} (hl : l ∈ dets U j v e) :
    0 < l ∧ 2^e.2 ≤ l ∧ l < 2*2^e.2 ∧ (j*v).Coprime l := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hl
  obtain ⟨hm,he⟩ := mem_filter.mp hx
  have hp := a.toPair.primitive hm
  have hb := a.positive
  have hn : 0 < (Δ j v x).natAbs := by
    by_contra! hu
    rw [Nat.eq_zero_of_le_zero hu,Nat.coprime_zero_right] at hp
    omega
  have hlog := congrArg Prod.snd he
  change Nat.log 2 (Δ j v x).natAbs = e.2 at hlog
  rw [← hlog]
  exact ⟨hn,Nat.pow_log_le_self _ hn.ne',by rw [mul_comm,← pow_succ]; exact Nat.lt_pow_succ_log_self (by decide) _,hp⟩
theorem unit : IsCoprime r ((j*v:ℕ):ℤ) :=
  a.toPair.units.isCoprime.symm.of_isCoprime_of_dvd_left Int.dvd_natAbs_self
theorem inverse : ∃ b c : ℤ, (v:ℤ) ∣ r*b-1 ∧ r ∣ (v:ℤ)*c-1 := by
  have hh := a.unit
  rw [Nat.cast_mul] at hh
  obtain ⟨b,c,h⟩ := hh.of_mul_right_right
  exact ⟨b,c,⟨-c,by linear_combination h⟩,⟨-b,by linear_combination h⟩⟩
def strip (d : ℕ) : Strip23 where
  r := r
  j := j
  v := v
  ι := a.inverse.choose
  a := a.inverse.choose_spec.choose
  X := X
  sgn := e.1
  D := dets U j v e
  S := ∅
  K := (K H i).span
  Y := 1
  φ := phi (K H i) (j*v)
  V := mother
  src := (normalized H i X d j v r).src (fun l => (pick U j v e l).1)
    (fun l => (pick U j v e l).2) 0 (by change HasCompactSupport (fun _ : Plane => (0:ℂ)); exact HasCompactSupport.zero)
  hr := by have := a.toPair.rpos; omega
  hj := Nat.lt_trans Nat.zero_lt_one a.left.big
  hv := Nat.lt_trans Nat.zero_lt_one a.right.big
  hι := a.inverse.choose_spec.choose_spec.1
  ha := a.inverse.choose_spec.choose_spec.2
  hl := by simp
  hk := by intro k hk; have := (mem_Icc.mp hk).1; have := (K H i).pos; omega
  unity := by simp
  out := fun _ h hp => phi_out _ (by have := a.positive; omega) h hp
def track (d : ℕ) : Track23 (a.strip d) where
  a := normalized H i X d j v r
  j' := v
  t := ((j:ℤ)-v)/r
  i l := (pick U j v e l).1
  i' l := (pick U j v e l).2
  X := rfl
  r := rfl
  v := rfl
  vd := dvd_refl _
  common := Nat.mul_comm j v
  shift := Int.mul_ediv_cancel' a.div
  unit := a.unit
theorem bin (d : ℕ) : (a.track d).Bin (shell U j v e) where
  sign := a.sign
  cp := a.cop
  range := fun _ hx _ hy => a.toPair.gap (mem_filter.mp hx).1 (mem_filter.mp hy).1
  hit := by
    intro l hl
    obtain ⟨hm,he⟩ := picks (show l ∈ dets U j v e from hl)
    refine ⟨hm,?_⟩
    change Δ j v (pick U j v e l) = -e.1*l
    rw [signed hm,he]
  covers := fun x hx => ⟨_,mem_image_of_mem (fun y => (Δ j v y).natAbs) hx,signed hx⟩

theorem actual {C : Finset Four} {Q : Finset ℕ} (d : ℕ) (h : Cover C Q) :
    chunk h (M H i).test X R (N H i) (K H i) r j v (shell U j v e) =
    (a.track d).actualBin (shell U j v e) h R (N H i).span (N H i).val := by
  unfold chunk Track23.actualBin
  apply sum_congr rfl
  intro k hk
  have hk' := (a.strip d).hk k hk
  have hp : 0 < (a.strip d).P := Nat.lt_trans Nat.zero_lt_one a.positive
  rw [show (a.strip d).φ.f (Real.log (k*(a.strip d).P:ℕ)) = ((K H i).val k:ℂ) from
    phi_value _ hp hk']
  rfl
end Tile
end MX49
