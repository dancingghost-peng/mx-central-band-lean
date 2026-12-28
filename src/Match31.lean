import Origin31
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
variable (a : Sources31) {N : ℕ} {ε K : ℝ}

abbrev Roster (N : ℕ) (sg : ℤ) :=
  {u : Bool × ℕ // (a.atQ N u.1).live u.2 ∧ (u.1 = false ∨ sg = 1)}

def oldAmplitude (i : Disc N) (x : ℕ) :=
  (Real.sqrt (ratio (qNew i) (N/qNew i)):ℂ) *
    ∑ d ∈ (oldM i).divisors, if d ∣ x then (Real.sqrt d:ℂ) *
      ((∏ p ∈ (oldM i).primeFactors, localRow31 (corr31 ((a.native i).eig i.1) p)
        true (decide (p ∣ d)) : ℝ):ℂ) * (a.native i).mode i.1 (x/d) else 0

theorem amp_eq31 (sf : Squarefree N) (i : Disc N) (hl : (a.native i).live i.1) (x : ℕ) :
    a.oldAmplitude i x /
      (Real.sqrt (bkBase i.2.2 ((a.native i).k i.1) ((a.native i).ν i.1)):ℂ) =
    a.lifted i x := by
  have hm : oldM i ∣ N := (dvd_mul_left _ (qNew i)).trans i.2.1.property.2
  rw [oldAmplitude,lifted,mul_div_assoc,Finset.sum_div]
  congr 1
  apply sum_congr rfl
  intro d hd
  rw [xi31_rows (sf.squarefree_of_dvd hm) hd,Modes31.rho,if_pos hl]
  split <;> ring

/-- The uncut oldspace decomposition at the original level.
The same vector labels appear in the raw forward trace and (4.23)-(4.24).
Unit phase may depend on the vector but not on the Fourier index. -/
structure Match (N : ℕ) (sg : ℤ) where
  enum : a.Origins N sg ≃ a.Roster N sg
  hol : ∀ i, (enum i).val.1 = i.val.2.2
  weight : ∀ i, (a.atQ N (enum i).val.1).k (enum i).val.2 = (a.native i.val).k i.val.1
  spec : ∀ i, (a.atQ N (enum i).val.1).ν (enum i).val.2 = (a.native i.val).ν i.val.1
  sign : ∀ i, (a.atQ N (enum i).val.1).odd (enum i).val.2 = (a.native i.val).odd i.val.1
  phase : a.Origins N sg → ℂ
  unit : ∀ i, ‖phase i‖ = 1
  expansion : ∀ i x, 0 < x →
    (a.atQ N (enum i).val.1).mode (enum i).val.2 x = phase i * a.oldAmplitude i.val x

variable {sg : ℤ}

def whole (χ : ℝ → ℂ) (t : ℝ) (x y : ℕ) (u : a.Roster N sg) :=
  let g := a.atQ N u.val.1
  let k := u.val.2
  transformD χ sg u.val.1 (g.k k) (g.ν k) (if g.odd k then -1 else 1) t *
    (g.rho k x * star (g.rho k y))

theorem Match.rho31 {a : Sources31} (m : a.Match N sg) (sf : Squarefree N)
    (i : a.Origins N sg) {x : ℕ} (hx : 0 < x) :
    (a.atQ N (m.enum i).val.1).rho (m.enum i).val.2 x = m.phase i * a.lifted i.val x := by
  rw [Modes31.rho,if_pos (m.enum i).property.1,m.expansion i x hx,m.weight,m.spec,m.hol,
      mul_div_assoc,a.amp_eq31 sf i.val i.property.1]

theorem group_atom31 (b : a.Budget ε K) (sf : Squarefree N)
    (m : a.Match N sg) (χ : ℝ → ℂ) (t : ℝ) {x y : ℕ} (hx : 0 < x) (hy : 0 < y)
    (i : Disc N) (k : ↥((a.native i).shell sg i.1)) :
    a.whole χ t x y (m.enum ((a.ungroup sg) ⟨i,k⟩)) =
      (a.books31 b sg sf).discTest χ sg i t k.val *
      ((a.books31 b sg sf).coefficient i k.val x * star ((a.books31 b sg sf).coefficient i k.val y)) := by
  let v := (a.ungroup sg) ⟨i,k⟩
  unfold whole
  dsimp only
  rw [m.rho31 sf v hx,m.rho31 sf v hy,m.weight v,m.spec v,m.sign v,m.hol v,
    ← mul_assoc,phase_drop _ _ _ _ (m.unit v),mul_assoc]
  rw [← a.lifted_eq b sf sg i k.val k.property hx,← a.lifted_eq b sf sg i k.val k.property hy]
  rfl
end Sources31

end Spec

end Estimate
end MX19
