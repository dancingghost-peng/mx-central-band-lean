import Names32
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
attribute [local irreducible] code32 origin32 key32
structure Base32 (s : Seeds32) : Prop where
  dr : ∀ α : ℝ, 0 < α → ∃ C : ℝ, ∀ q, Squarefree q →
    ∀ h, (s.basis32 q h).modes.D47 C α
  pos : ∀ q, Squarefree q → (s.basis32 q false).modes.Direct32
  weil : Weil31
  zeta : ∃ Z, lower113 Z

namespace Base32
variable {s : Seeds32} (a : Base32 s)
def originals : Originals31 where
  basis := s.basis32
  drappeau := a.dr
  kuznetsov q h := by
    obtain ⟨Z,hz⟩ := a.zeta
    obtain ⟨C,d⟩ := a.dr (allowance 1) (by unfold allowance;norm_num)
    exact (s.basis32 q false).modes.from_pos32 (d q h false)
      ((s.basis32 q false).modes.direct32 hz (a.pos q h))
  weil := a.weil
  zeta := a.zeta

def old32 (N : ℕ) : Sources31.OldSpace a.originals.fields N where
  enum := s.label32 N
  hol _ := rfl
  weight i := s.label_prop32 (fun q h => (s q h).k) i
  spec i := s.label_prop32 (fun q h => (s q h).ν) i
  sign i := s.label_prop32 (fun q h => (s q h).odd) i
  phase _ := 1
  unit _ := norm_one
  identity i x y _ := by
    let v := i.val
    have h : origin32 v.1 = (qNew v,1) := i.property.2.1
    have h₀ : s.live32 (qNew v) v.2.2 v.1 := i.property.1
    change s.field32 N v.2.2 (code32 (key32 v.1) (qNew v) (oldM v)) x y =
      vector31 (oldM v).divisors (a.originals.sources.liftScalar31 v 1)
        (s.field32 (qNew v) v.2.2 v.1) x y
    rw [s.initial32 _ _ h₀ h]
    have he : (a.originals.sources.native v).eig v.1 = (s (qNew v) v.2.2).L (key32 v.1) := by
      change (s (origin32 v.1).1 v.2.2).L (key32 v.1) = _
      rw [h]
    unfold Seeds32.field32
    rw [origin_code32,key_code32]
    have key : a.originals.sources.liftScalar31 v 1 =
        scalar32 (qNew v) (N/qNew v) (oldM v) ((s (qNew v) v.2.2).L (key32 v.1)) := by
      funext d
      rw [Sources31.liftScalar31,he,one_mul]
      rfl
    rw [key]; rfl

def Back : Prop := ∀ N, Squarefree N → ∀ sg, sg=1 ∨ sg= -1 →
    a.originals.sources.Reverse32 N sg

def assemble (b : a.Back) : Inputs31 where
  toOriginals31 := a.originals
  old N _ := a.old32 N
  inverse N sf sg hs := a.originals.sources.reverse32 sf hs (b N sf sg hs)
end Base32
end Spec

end Estimate
end MX19
