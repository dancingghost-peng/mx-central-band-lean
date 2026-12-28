import Levels69
open Finset Filter
noncomputable section
namespace MX69
open MX MX66G MX66J
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000
open DirichletCharacter
open MX54 (Ch prim LS)

open MX19 (Cover Smooth high root freqTerm)
open MX48 (Scale)
variable {q c X : ℕ}

def window (s : MX48.Scale) (q : ℕ) : Cover ∅ ∅ where
  qs := {q}
  ms := s.span
  ψ₀ := fun _ => 1
  ψ := s.val
  qsub := empty_subset _
  msub := by simp [MX19.Mset]
  qhi := by simp
  mhi := by simp [MX19.Mset]
  qlo := by simp
  mlo := fun _ _ => ContDiffBump.nonneg _

theorem smooth (s : MX48.Scale) (hq : 1 < q) : Smooth (window s q) s.test := by
  refine ⟨?_,fun _ => rfl,?_,?_⟩
  · simpa [window] using hq
  · intro m hm
    apply MX48.Scale.vanishes
    change m ∉ Icc ((s.n+1)/2) (5*s.n) at hm
    rw [mem_Icc] at hm
    rcases (show 2*m ≤ s.n ∨ 5*s.n < m by omega) with h | h
    · left; exact_mod_cast h
    · right; exact_mod_cast h
  · intro m hm
    change Complex.ofReal (s.bump m) = 0
    rw [MX48.Scale.vanishes _ _ (Or.inl (by
      have : (m:ℝ) < 0 := by exact_mod_cast hm
      linarith [Nat.cast_nonneg (α:=ℝ) s.n])),Complex.ofReal_zero]

def reprU (y : (ZMod q)ˣ) := y.val.val
lemma repr_mem [NeZero q] (y : (ZMod q)ˣ) : reprU y ∈ MX19.units q :=
  mem_filter.mpr ⟨mem_range.mpr (ZMod.val_lt _),
    (ZMod.isUnit_iff_coprime ..).mp (by rw [reprU,ZMod.natCast_zmod_val]; exact y.isUnit)⟩

def posLine (s : MX48.Scale) (X : ℕ) (y : (ZMod q)ˣ) :=
  ∑ m ∈ s.span, if reprU y*m % q = X%q then s.val m else 0

theorem line_split [NeZero q] (s : MX48.Scale) (X : ℕ) (hq : 1 < q) (y : (ZMod q)ˣ) :
    (posLine s X y:ℂ) = freqTerm s.test q 0 0 + high X q (reprU y) s.test := by
  have h := MX53.back (window s q) s.test (smooth s hq) X (mem_singleton_self q) (repr_mem y)
  rw [add_comm]
  exact (sub_eq_iff_eq_add.mp h.symm)

def posSum (s : MX48.Scale) (F : Finset UVJ) (X c q : ℕ) : ℝ :=
  if h : 0 < c ∧ 0 < q then
    letI : NeZero c := ⟨h.1.ne'⟩
    letI : NeZero q := ⟨h.2.ne'⟩
    ∑ y : (ZMod q)ˣ, MX65.lifted c q y (pile F (c*q)) * posLine s X y
  else 0

def highSum (s : MX48.Scale) (F : Finset UVJ) (X c q : ℕ) : ℂ :=
  if h : 0 < c ∧ 0 < q then
    letI : NeZero c := ⟨h.1.ne'⟩
    letI : NeZero q := ⟨h.2.ne'⟩
    ∑ y : (ZMod q)ˣ, (MX65.lifted c q y (pile F (c*q)):ℂ) * high X q (reprU y) s.test
  else 0

theorem split_q (s : MX48.Scale) (F : Finset UVJ) (X : ℕ) (hc : 0 < c) (hq : 1 < q) :
    (posSum s F X c q:ℂ) = freqTerm s.test q 0 0 * (mass F (c*q):ℂ) + highSum s F X c q := by
  letI : NeZero c := ⟨hc.ne'⟩
  letI : NeZero q := ⟨by omega⟩
  have h : 0 < c ∧ 0 < q := ⟨hc,by omega⟩
  have hv : mass F (c*q) =
      ∑ y : (ZMod q)ˣ, MX65.lifted c q y (pile F (c*q)) := by
    rw [mass_eq (Nat.mul_pos hc h.2)]
    exact (MX65.first_frequency ..).symm
  rw [posSum,highSum,dif_pos h,dif_pos h,hv,Complex.ofReal_sum,Complex.ofReal_sum,mul_sum,
    ←sum_add_distrib]
  apply sum_congr rfl
  intro y _
  rw [Complex.ofReal_mul,line_split s X hq]
  ring
end MX69
