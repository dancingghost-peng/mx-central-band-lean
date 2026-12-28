import Meas31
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

/-- The first coordinate now denotes a vector label, not a shell. -/
def native (i : Disc N) := a.atQ (qNew i) i.2.2
def chosen (sg : ℤ) (i : Disc N) :=
  (a.native i).live i.1 ∧ (a.native i).fresh i.1 ∧ (i.2.2 = false ∨ sg = 1)
abbrev Origins (N : ℕ) (sg : ℤ) := {i : Disc N // a.chosen sg i}
abbrev Grouped (N : ℕ) (sg : ℤ) :=
  Σ i : Disc N, ↥((a.native i).shell sg i.1)
def height31 (i : Disc N) := indexD i.2.2 ((a.native i).k i.1) ((a.native i).ν i.1)

def ungroup (sg : ℤ) : a.Grouped N sg ≃ a.Origins N sg where
  toFun u := ⟨(u.2.val,u.1.2),by
    obtain ⟨h,g,t,_⟩ := (a.native u.1).shell_mem.mp u.2.property
    exact ⟨h,g,t⟩⟩
  invFun v := ⟨(a.height31 v.val,v.val.2),
    ⟨v.val.1,(a.native v.val).shell_mem.mpr
      ⟨v.property.1,v.property.2.1,v.property.2.2,rfl⟩⟩⟩
  left_inv := by
    rintro ⟨⟨j,z⟩,⟨i,hi⟩⟩
    have e := ((a.native (N:=N) (j,z)).shell_mem.mp hi).2.2.2
    change j = a.height31 (N:=N) (i,z) at e
    subst j;rfl
  right_inv _ := rfl

def lifted (i : Disc N) (x : ℕ) :=
  (Real.sqrt (ratio (qNew i) (N/qNew i)):ℂ) *
    ∑ d ∈ (oldM i).divisors, if d ∣ x then
      (Real.sqrt d:ℂ) * (xi31 ((a.native i).eig i.1) (oldM i) d:ℂ) *
        (a.native i).rho i.1 (x/d) else 0

theorem lifted_eq (b : a.Budget ε K) (sf : Squarefree N) (sg : ℤ)
    (i : Disc N) (k : ℕ) (hk : k ∈ (a.native i).shell sg i.1)
    {x : ℕ} (hx : 0 < x) :
    a.lifted (k,i.2) x = (a.books31 b sg sf).coefficient i k x := by
  obtain ⟨hl,hf,_⟩ := (a.native i).shell_mem.mp hk
  have t := a.new (qNew i) (sf.squarefree_of_dvd (q_dvd i)) i.2.2
  let g := a.native i
  change (Real.sqrt (ratio (qNew i) (N/qNew i)):ℂ) *
      (∑ d ∈ (oldM i).divisors, if d ∣ x then
      (Real.sqrt d:ℂ) * (xi31 (g.eig k) (oldM i) d:ℂ) * g.rho k (x/d) else 0) =
    g.rho k 1 * ∑ d ∈ (oldM i).divisors, if d ∣ x then
      ((Real.sqrt (ratio (qNew i) (N/qNew i))*Real.sqrt d:ℝ):ℂ) *
      (xi31 (g.eig k) (oldM i) d:ℂ) * (g.eig k (x/d):ℂ) else 0
  rw [mul_sum,mul_sum]
  apply sum_congr rfl
  intro d _
  split
  next h =>
    have he : g.rho k 1 * (g.eig k (x/d):ℂ) = g.rho k (x/d) :=
      t.coeff hl hf (Nat.div_pos (Nat.le_of_dvd hx h) (Nat.pos_of_dvd_of_pos h hx))
    rw [← he,Complex.ofReal_mul];ring
  · ring

end Sources31

end Spec

end Estimate
end MX19
