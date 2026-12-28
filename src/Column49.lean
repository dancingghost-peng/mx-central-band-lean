import Form49
import Budget49
open Finset Filter
noncomputable section
namespace MX49
open MX MX19 MX18 MX48
open scoped Classical ContDiff
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
variable {H i X R U j v : ℕ} {r : ℤ} {e : ℤ × ℕ}
open MX19.Estimate MX19.Estimate.Spec MX19.Bands23 MX19.Track23
open Real
namespace Tile
variable (a : Tile H i X R U j v r e) {d n m : ℕ} {b : ℝ}
variable (A : Bands23) (neg : Bool)

def row (d n m : ℕ) := (a.track d).chart A (a.windows d n) m neg
def vector (X H i d j v U : ℕ) (e : ℤ × ℕ) (r : ℤ) (m l : ℕ) (y L : ℝ) (neg : Bool) :=
  coeffs (K H i).n j v (N H i).n (Qs d).n r (2^m) L (M H i).n
    (pick U j v e l).1 (pick U j v e l).2 X y neg

theorem column (hd : 4 ≤ (Qs d).n) {L : ℝ} (hL : 0 < L) (l : ℕ) (y : ℝ) (z : Plane) :
    (a.row A neg d n m).F y l z =
    fixed.eval L (vector X H i d j v U e r m l y L neg,z+move (C H i j v) (2^m)) := by
  let f := (pick U j v e l).1
  let f' := (pick U j v e l).2
  let s := normalized H i X d j v r
  have hj : 0 < (j:ℝ) := by exact_mod_cast Nat.lt_trans Nat.zero_lt_one a.left.big
  have hv : 0 < (v:ℝ) := by exact_mod_cast Nat.lt_trans Nat.zero_lt_one a.right.big
  have hk : 0 < ((K H i).n:ℝ) := by exact_mod_cast (K H i).pos
  have hq : 0 < ((Qs d).n:ℝ) := by exact_mod_cast (Qs d).pos
  have raw : (((a.row A neg d n m).src.p l (z 0)).f y) =
      MX49.orient neg (s.main f f' (z 0) y) := by cases neg <;> rfl
  change ((pad (z+move (C H i j v) (2^m)):ℂ) * ((((a.row A neg d n m).src.p l (z 0)).f y) *
    Source23.oscill r v y z)) = _
  rw [raw]
  unfold s
  rw [main_wave _ _ _ _ _ _ _ _ _ _ _ hd]
  unfold vector C
  rw [Nat.cast_mul]
  exact formula (M:=(M H i).n) (N:=(N H i).n) (h:=f) (h':=f') (r:=r) (y:=y) (X:=X)
    neg z hk hj hv hq (by positivity : 0 < (2:ℝ)^m) hL

theorem active (y : ℝ) (hy : (a.row A neg d n m).Active y) :
    let Q := ((Qs d).n:ℝ)
    (Q < 2*y ∧ y ≤ 5*Q) ∧ |(((K H i).n:ℝ)*j-(K H i).n*v)/r/Q| ≤ 16 := by
  intro Q
  obtain ⟨l,_,k,hk,ht⟩ := hy
  have hk' := (a.strip d).hk k hk
  have hl : ((K H i).n:ℝ) ≤ 2*k := by
    have hu := (mem_Icc.mp (show k ∈ (K H i).span from hk)).1
    exact_mod_cast (show (K H i).n ≤ 2*k by omega)
  let z := log (k*(j*v):ℕ)
  let f := (pick U j v e l).1
  let f' := (pick U j v e l).2
  let s := normalized H i X d j v r
  have ht' : s.main f f' z y ≠ 0 := by
    intro he
    apply ht
    have hq : ((a.row A neg d n m).test l k).f y = MX49.orient neg (s.main f f' z y) := by cases neg <;> rfl
    rw [hq,he]; simp [MX49.orient]
  obtain ⟨hu,hv⟩ := main_support H i X d j v r f f' z y ht'
  have hp : 0 < j*v := by have := a.positive; omega
  have hj : 0 < j := by have := a.left.big; omega
  have hv' : 0 < v := by have := a.right.big; omega
  have hq : 0 < Q := by unfold Q; exact_mod_cast (Qs d).pos
  have hr : r ≠ 0 := by have := a.toPair.rpos; omega
  have hh : 0 < (k:ℝ) := by exact_mod_cast hk'
  have he : (((K H i).n:ℝ)*j-(K H i).n*v)/r/Q =
      (K H i).n/k*(s.step z/Q) := by
    change _ = (K H i).n/(k:ℝ)*((exp z/v-exp z/j)/r/Q)
    unfold z
    rw [exp_log (by positivity),Nat.cast_mul,Nat.cast_mul]
    field_simp
  refine ⟨hu,?_⟩
  have hs : |s.step z/Q| ≤ 5 := by
    rw [abs_div,abs_of_pos hq,div_le_iff₀ hq,abs_le]
    change Q < 2*(y+s.step z) ∧ y+s.step z ≤ 5*Q at hv
    change Q < 2*y ∧ y ≤ 5*Q at hu
    constructor <;> linarith
  rw [he,abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ (K H i).n/k)]
  exact (mul_le_mul ((div_le_iff₀ hh).mpr hl) hs (abs_nonneg _) (by norm_num)).trans (by norm_num)
end Tile
end MX49
