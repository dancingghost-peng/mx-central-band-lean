import Moment18
import Mix
open Finset
noncomputable section
namespace MX19
set_option autoImplicit false
set_option maxHeartbeats 2000000
open MX18
open scoped ContDiff

/-- Divide a finite support only on its divisible fibre. -/
def slice (D : Finset ℕ) (e : ℕ) := (D.filter (fun d => e ∣ d)).image (· / e)

theorem slice_sum (D : Finset ℕ) {e : ℕ} (_he : 0 < e) (f : ℕ → ℂ) :
    ∑ j ∈ slice D e, f j = ∑ j ∈ D, if e ∣ j then f (j/e) else 0 := by
  rw [slice,sum_image,← sum_filter]
  intro x hx y hy heq
  have h₁ := Nat.mul_div_cancel' (mem_filter.mp hx).2
  have h₂ := Nat.mul_div_cancel' (mem_filter.mp hy).2
  exact h₁.symm.trans ((congrArg (e * ·) heq).trans h₂)

theorem slice_mem {D : Finset ℕ} {e d : ℕ} (h : d ∈ slice D e) : e*d ∈ D := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp h
  rw [Nat.mul_div_cancel' (mem_filter.mp hx).2]
  exact (mem_filter.mp hx).1

theorem slice_pos {D : Finset ℕ} (hd : ∀ d ∈ D, 0 < d) {e d : ℕ}
    (h : d ∈ slice D e) : 0 < d := Nat.pos_of_mul_pos_left (hd _ (slice_mem h))

theorem slice_count (D E : Finset ℕ) {U : ℕ}
    (hd : ∀ d ∈ D, 0 < d ∧ d.divisors.card ≤ U) :
    ∑ e ∈ E, (slice D e).card ≤ D.card*U := by
  apply le_trans _ (e_count D E id U (fun d h => (hd d h).2) (fun d h => (hd d h).1.ne'))
  exact sum_le_sum fun _ _ => card_image_le

def goodDiv (level : ℕ) (D : Finset ℕ) :=
  (D.biUnion Nat.divisors).filter (fun e => e.Coprime level)

theorem good_pos {level : ℕ} {D : Finset ℕ} {e : ℕ} (h : e ∈ goodDiv level D) :
    0 < e := by
  obtain ⟨d,_,hd⟩ := mem_biUnion.mp (mem_filter.mp h).1
  exact Nat.pos_of_mem_divisors hd

def col (D : Finset ℕ) (v : ℕ → ℂ) (L : ℕ → ℝ) :=
  ∑ d ∈ D, v d * (L d : ℂ)
def pull (v : ℕ → ℂ) (e d : ℕ) := v (e*d)

def joined (D S : Finset ℕ) (v w : ℕ → ℂ) (L : ℕ → ℝ) :=
  ∑ d ∈ D, ∑ l ∈ S, v d * w l * (L (d*l):ℂ)

/-- Euler identities at the new level, with bad primes excluded. -/
def Forward (level : ℕ) (L : ℕ → ℝ) :=
  ∀ d l : ℕ, 0 < d → 0 < l →
    (L d:ℂ)*L l = ∑ e ∈ d.divisors.filter (fun e => e.Coprime level),
      if e ∣ l then (L (d/e*(l/e)):ℂ) else 0

theorem multiply {level : ℕ} {L : ℕ → ℝ} (h : Forward level L)
    {D S : Finset ℕ} (hd : ∀ d ∈ D, 0 < d) (hs : ∀ l ∈ S, 0 < l)
    (v w : ℕ → ℂ) :
    col D v L * col S w L =
      ∑ e ∈ goodDiv level D, joined (slice D e) (slice S e) (pull v e) (pull w e) L := by
  let E := goodDiv level D
  let f := fun d l e : ℕ => if e ∣ d then
    (if e ∣ l then v d*w l*(L (d/e*(l/e)):ℂ) else 0) else 0
  have pair (d : ℕ) (had : d ∈ D) (l : ℕ) (hal : l ∈ S) :
      (v d * L d) * (w l * L l) = ∑ e ∈ E, f d l e := by
    rw [show (v d * L d) * (w l * L l) = (v d*w l)*((L d:ℂ)*L l) by ring,
      h d l (hd d had) (hs l hal),mul_sum]
    have eq : d.divisors.filter (fun e => e.Coprime level) = E.filter (fun e => e ∣ d) := by
      ext e
      constructor
      · intro he
        obtain ⟨hm,hc⟩ := mem_filter.mp he
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_biUnion.mpr ⟨d,had,hm⟩,hc⟩,
          (Nat.mem_divisors.mp hm).1⟩
      · intro he
        obtain ⟨hm,hc⟩ := mem_filter.mp he
        exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hc,(hd _ had).ne'⟩,(mem_filter.mp hm).2⟩
    rw [eq,sum_filter]
    apply sum_congr rfl
    intro e _
    simp [f,mul_ite]
  simp only [col,sum_mul,mul_sum]
  rw [sum_comm,sum_congr rfl (fun d had => sum_congr rfl (pair d had))]
  conv_lhs => enter [2,d]; rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro e he
  have hp := good_pos he
  rw [joined,slice_sum _ hp]
  apply sum_congr rfl
  intro d _
  by_cases he' : e ∣ d
  · rw [if_pos he',slice_sum _ hp]
    apply sum_congr rfl
    intro l _
    by_cases hl : e ∣ l
    · simp [f,he',hl,pull,Nat.mul_div_cancel' he',Nat.mul_div_cancel' hl]
    · simp [f,he',hl]
  · simp [he',f]

theorem pull_axis (p : Test) {Y : ℝ} (hy : 0 < Y) {r e : ℕ} (_hr : 0 < r)
    (he : 0 < e) (a : ℤ) :
    pull (axisWeight p Y r a) e = axisWeight p (Y/e) r (a*e) := by
  funext l
  unfold pull axisWeight Test.sample
  push_cast
  rw [show a/(r:ℝ)*(e*(l:ℝ)) = a*(e:ℝ)/r*l by ring,
      show e*(l:ℝ)/Y = l/(Y/(e:ℝ)) by field_simp]
end MX19
