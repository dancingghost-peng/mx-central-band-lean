import Physical31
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
namespace Sources31
variable (a : Sources31) {N : ℕ}

structure Waves where
  funs : ℕ → Bool → ℕ → Field31
  realize : ∀ q, Squarefree q → ∀ h i, (a.atQ q h).live i →
    Physical31 h ((a.atQ q h).k i) ((a.atQ q h).ν i) (funs q h i) ((a.atQ q h).mode i)

def liftScalar31 (i : Disc N) (w : ℂ) (d : ℕ) : ℂ :=
  w * (Real.sqrt (ratio (qNew i) (N/qNew i)):ℂ) *
    ((∏ p ∈ (oldM i).primeFactors, localRow31 (corr31 ((a.native i).eig i.1) p)
        true (decide (p ∣ d)) : ℝ):ℂ)

variable {a}
structure OldSpace (w : a.Waves) (N : ℕ) where
  enum : a.Origins N 1 ≃ a.Roster N 1
  hol : ∀ i, (enum i).val.1 = i.val.2.2
  weight : ∀ i, (a.atQ N (enum i).val.1).k (enum i).val.2 = (a.native i.val).k i.val.1
  spec : ∀ i, (a.atQ N (enum i).val.1).ν (enum i).val.2 = (a.native i.val).ν i.val.1
  sign : ∀ i, (a.atQ N (enum i).val.1).odd (enum i).val.2 = (a.native i.val).odd i.val.1
  phase : a.Origins N 1 → ℂ
  unit : ∀ i, ‖phase i‖ = 1
  identity : ∀ i x y, 0 < y →
    w.funs N (enum i).val.1 (enum i).val.2 x y =
    vector31 (oldM i.val).divisors (a.liftScalar31 i.val (phase i))
      (w.funs (qNew i.val) i.val.2.2 i.val.1) x y

variable {w : a.Waves}
theorem OldSpace.mode_formula (m : OldSpace w N) (sf : Squarefree N)
    (i : a.Origins N 1) (n : ℕ) (hn : 0 < n) :
    (a.atQ N (m.enum i).val.1).mode (m.enum i).val.2 n =
    m.phase i * a.oldAmplitude i.val n := by
  have hi := sf.squarefree_of_dvd (q_dvd i.val)
  have f := w.realize _ hi _ _ i.property.1
  have g := w.realize _ sf _ _ (m.enum i).property.1
  have castP {h h' : Bool} {k k' : ℕ} {e e' : ℝ} {F : Field31} {A : ℕ → ℂ}
      (p : Physical31 h k e F A) (eh : h=h') (ek : k=k') (ee : e=e') :
      Physical31 h' k' e' F A := by subst h';subst k';subst e';exact p
  have e := derive31 f (castP g (m.hol i) (m.weight i) (m.spec i))
    ((a.native i.val).admissible i.val.1 i.property.1)
    (fun _ hd => Nat.pos_of_mem_divisors hd) (m.identity i) hn
  rw [e,oldAmplitude,mul_sum,mul_sum]
  apply sum_congr rfl
  intro d _
  change (if d ∣ n then a.liftScalar31 i.val (m.phase i) d * (Real.sqrt d:ℂ) *
    (a.native i.val).mode i.val.1 (n/d) else 0) = _
  unfold liftScalar31
  split <;> ring

def plusOrigin {sg : ℤ} (i : a.Origins N sg) : a.Origins N 1 :=
  ⟨i.val,i.property.1,i.property.2.1,Or.inr rfl⟩
def plusRoster {sg : ℤ} (v : a.Roster N sg) : a.Roster N 1 :=
  ⟨v.val,v.property.1,Or.inr rfl⟩

def OldSpace.restrict (m : OldSpace w N) (sg : ℤ) : a.Origins N sg ≃ a.Roster N sg where
  toFun u := ⟨(m.enum (plusOrigin u)).val,(m.enum (plusOrigin u)).property.1,by
    rw [m.hol];exact u.property.2.2⟩
  invFun v := ⟨(m.enum.symm (plusRoster v)).val,(m.enum.symm (plusRoster v)).property.1,
    (m.enum.symm (plusRoster v)).property.2.1,by
      rw [← m.hol,m.enum.apply_symm_apply];exact v.property.2⟩
  left_inv u := by
    apply Subtype.ext
    exact congrArg (fun i : a.Origins N 1 => i.val) (m.enum.symm_apply_apply (plusOrigin u))
  right_inv v := by
    apply Subtype.ext
    exact congrArg (fun i : a.Roster N 1 => i.val) (m.enum.apply_symm_apply (plusRoster v))

def OldSpace.match31 (m : OldSpace w N) (sf : Squarefree N) (sg : ℤ) : a.Match N sg where
  enum := m.restrict sg
  hol i := m.hol (plusOrigin i)
  weight i := m.weight (plusOrigin i)
  spec i := m.spec (plusOrigin i)
  sign i := m.sign (plusOrigin i)
  phase i := m.phase (plusOrigin i)
  unit i := m.unit (plusOrigin i)
  expansion i n hn := m.mode_formula sf (plusOrigin i) n hn

end Sources31

end Spec

end Estimate
end MX19
