import Seeds32
open Finset
open MeasureTheory Real FourierTransform
open scoped FourierTransform ContDiff
noncomputable section
namespace MX19
set_option autoImplicit false
set_option maxHeartbeats 400000
open MX18
open Filter
open MX
open scoped Classical
namespace Estimate


namespace Spec
open Set

open scoped Topology
attribute [local irreducible] code32 origin32 key32
namespace Seeds32
variable (s : Seeds32) {N : ℕ}
abbrev originList (N : ℕ) := {v : Disc N //
    live32 s (qNew v) v.2.2 v.1 ∧ origin32 v.1 = (qNew v,1) ∧ (v.2.2 = false ∨ (1:ℤ)=1)}
abbrev fullList (N : ℕ) := {u : Bool × ℕ // live32 s N u.1 u.2 ∧ (u.1=false ∨ (1:ℤ)=1)}

def liftName (i : originList s N) : fullList s N := by
  let v := i.val
  refine ⟨(v.2.2,code32 (key32 v.1) (qNew v) (oldM v)),?_,Or.inr rfl⟩
  have h := i.property.1.2
  change (s (origin32 v.1).1 v.2.2).live (key32 v.1) ∧
      (s (origin32 v.1).1 v.2.2).fresh (key32 v.1) at h
  have e := congrArg Prod.fst i.property.2.1
  change (origin32 v.1).1 = qNew v at e
  rw [e] at h
  change live32 s N v.2.2 (code32 (key32 v.1) (qNew v) (oldM v))
  rw [live32,origin_code32,key_code32]
  exact ⟨v.2.1.property,h⟩

def lowerName (i : fullList s N) : originList s N := by
  let j := i.val.2
  let q := (origin32 j).1
  let p : PairAt N := ⟨origin32 j,i.property.1.1⟩
  let c := code32 (key32 j) q 1
  have hq : 0 < q := Nat.pos_of_mem_divisors (mem_product.mp i.property.1.1.1).1
  refine ⟨(c,p,i.val.1),?_,origin_code32 (key32 j) q 1,Or.inr rfl⟩
  change live32 s q i.val.1 c
  unfold c
  rw [live32,origin_code32,key_code32,mem_product]
  simp only [mul_one]
  exact ⟨⟨⟨Nat.mem_divisors.mpr ⟨dvd_refl _,hq.ne'⟩,Nat.mem_divisors.mpr
    ⟨one_dvd _,hq.ne'⟩⟩,dvd_refl _⟩,i.property.1.2⟩

def label32 (N : ℕ) : originList s N ≃ fullList s N where
  toFun := s.liftName
  invFun := s.lowerName
  left_inv i := by
    apply Subtype.ext
    apply Prod.ext
    · change code32 (key32 (code32 (key32 i.val.1) (qNew i.val) (oldM i.val)))
        (origin32 (code32 (key32 i.val.1) (qNew i.val) (oldM i.val))).1 1 = i.val.1
      rw [key_code32,origin_code32]
      have hh := recover32 i.val.1
      rw [i.property.2.1] at hh
      exact hh
    refine Prod.ext ?_ rfl
    apply Subtype.ext
    exact origin_code32 (key32 i.val.1) (qNew i.val) (oldM i.val)
  right_inv i := by
    apply Subtype.ext
    refine Prod.ext rfl ?_
    change code32 (key32 (code32 (key32 i.val.2) (origin32 i.val.2).1 1))
      (origin32 i.val.2).1 (origin32 i.val.2).2 = _
    rw [key_code32,recover32]

theorem label_prop32 {α : Type} (u : ℕ → Bool → ℕ → α) (i : originList s N) :
    u (origin32 (s.label32 N i).val.2).1 (s.label32 N i).val.1
      (key32 (s.label32 N i).val.2) =
      u (origin32 i.val.1).1 i.val.2.2 (key32 i.val.1) := by
  change u (origin32 (code32 (key32 i.val.1) (qNew i.val) (oldM i.val))).1 i.val.2.2
    (key32 (code32 (key32 i.val.1) (qNew i.val) (oldM i.val))) = _
  rw [origin_code32,key_code32,i.property.2.1]
end Seeds32
end Spec

end Estimate
end MX19
