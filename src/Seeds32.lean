import Lift32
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
namespace Seeds32
variable (s : Seeds32) (N : ℕ) (h : Bool)
def live32 (i : ℕ) :=
  (origin32 i ∈ N.divisors ×ˢ N.divisors ∧ (origin32 i).1 * (origin32 i).2 ∣ N) ∧
    (s (origin32 i).1 h).live (key32 i) ∧ (s (origin32 i).1 h).fresh (key32 i)
def field32 (i : ℕ) : Field31 :=
  let q := (origin32 i).1
  copy32 q (N/q) (origin32 i).2 ((s q h).L (key32 i)) ((s q h).F (key32 i))

theorem finite32 (U : ℝ) :
    {i | live32 s N h i ∧
      (if h then ((s (origin32 i).1 h).k (key32 i):ℝ) ≤ U
        else (s (origin32 i).1 h).ν (key32 i) ≤ U^2)}.Finite := by
  apply Set.Finite.subset (Set.finite_iUnion (fun p : PairAt N =>
    ((s p.val.1 h).finite U).image (fun f => code32 f p.val.1 p.val.2)))
  intro i hi
  refine Set.mem_iUnion.mpr ⟨⟨origin32 i,hi.1.1⟩,key32 i,⟨hi.1.2.1,hi.2⟩,?_⟩
  exact recover32 i

theorem initial32 {i : ℕ} (hi : live32 s N h i) (hf : origin32 i = (N,1)) :
    field32 s N h i = (s N h).F (key32 i) := by
  have hp := Nat.pos_of_mem_divisors (mem_product.mp hi.1.1).1
  rw [hf] at hp
  unfold field32
  rw [hf]
  change 0 < N at hp
  simp [Nat.div_self hp,trivial32]

def basis32 : Surface31 N h where
  live := live32 s N h
  fresh i := origin32 i = (N,1)
  k i := (s (origin32 i).1 h).k (key32 i)
  ν i := (s (origin32 i).1 h).ν (key32 i)
  F := field32 s N h
  L i := (s (origin32 i).1 h).L (key32 i)
  odd i := (s (origin32 i).1 h).odd (key32 i)
  admissible i hi := (s _ h).admissible _ hi.2.1
  finite := finite32 s N h
  periodic i hi := (dilate_modes32 ((s _ h).physical _ hi.2.1)
    (origin32 i).2 (scalar32 (origin32 i).1 (N/(origin32 i).1) (origin32 i).2
      ((s (origin32 i).1 h).L (key32 i)))).periodic
  cont i hi := (dilate_modes32 ((s _ h).physical _ hi.2.1)
    (origin32 i).2 (scalar32 (origin32 i).1 (N/(origin32 i).1) (origin32 i).2
      ((s (origin32 i).1 h).L (key32 i)))).cont
  separation i hi n hn := ⟨_,(dilate_modes32 ((s _ h).physical _ hi.2.1)
    (origin32 i).2 (scalar32 (origin32 i).1 (N/(origin32 i).1) (origin32 i).2
      ((s (origin32 i).1 h).L (key32 i)))).positive n hn⟩
  eigen i hi hf := by
    have a := (s _ h).eigen _ hi.2.1 hi.2.2
    rw [initial32 s N h hi hf]
    have eq : (origin32 i).1 = N := congrArg Prod.fst hf
    rw [eq] at a ⊢
    exact a
  euler i hi hf := by
    have a := (s _ h).euler _ hi.2.1 hi.2.2
    simp only [hf] at a ⊢
    exact a
  law i hi hf := by
    have a := (s _ h).law _ hi.2.1 hi.2.2
    simp only [hf] at a ⊢
    exact a
end Seeds32
end Spec

end Estimate
end MX19
