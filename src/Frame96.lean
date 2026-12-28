import Basis96
open MeasureTheory Filter Set Real
open scoped Topology UpperHalfPlane ENNReal ContDiff MatrixGroups ComplexInnerProductSpace Classical
noncomputable section
namespace MX96
open MX91 ModularGroup
open scoped Modular Pointwise
open MX MX18 MX19 MX19.Estimate MX19.Estimate.Spec CongruenceSubgroup
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 44000
variable {n N i x y : ℕ} {sf : Squarefree n} {l : ℝ} {f : ℍ → ℂ} {s : Seeds32} {h : Bool} {sg : ℤ}
attribute [local irreducible] code32 origin32 key32
open MX90


/-- Physical fields only. Neither a fundamental-domain existence assertion,
nor a new/old decomposition, nor any arithmetic estimates enter this record. -/
structure Family (N : ℕ) where
  F : Bool → ℕ → Field31
  live : Bool → ℕ → Prop
  k : Bool → ℕ → ℕ
  ν : Bool → ℕ → ℝ
  odd : Bool → ℕ → Bool
  bk : Bool → ℕ → ℕ → ℂ
  dr : Bool → ℕ → ℕ → ℂ
  cut : Bool → ℝ → Finset ℕ

namespace Family
variable (a : Family N)
def atWt (h : Bool) (k i : ℕ) := a.live h i ∧ (h=true → a.k h i = k)
def tag (h : Bool) (i : ℕ) : Tag :=
  if h then (a.k h i,0,false) else (0,a.ν h i,a.odd h i)
def part (h : Bool) (w : Tag → ℂ) (x y : ℕ) (U : ℝ) :=
  ∑ i ∈ a.cut h U, w (a.tag h i) * a.bk h i x * star (a.bk h i y)

structure Valid : Prop where
  member : ∀ h k i, a.atWt h k i → a.F h i ∈ U39 N h k
  gram : ∀ h k i j, a.atWt h k i → a.atWt h k j →
    pet32 (μ33 N) (a.F h i) (a.F h j) = if i=j then 1 else 0
  total : ∀ h k G, G ∈ U39 N h k →
    (∀ i, a.atWt h k i → pet32 (μ33 N) (a.F h i) G = 0) → pet32 (μ33 N) G G = 0
  eigen : ∀ i, a.live false i → Sign42 (a.F false i) (a.odd false i) ∧
    Eigen37 (1/4+a.ν false i) (pull33 (a.F false i))
  range_ok : ∀ h i, a.live h i →
    if h then 2 ≤ a.k h i ∧ Even (a.k h i) else -(7/64)^2 ≤ a.ν h i
  window : ∀ h U, 1 ≤ U → ∀ i, i ∈ a.cut h U ↔ a.live h i ∧
    if h then (a.k h i:ℝ) ≤ U else ‖order (a.ν h i)‖ ≤ U
  common : ∀ h i, a.live h i → ∀ n : ℕ, 0<n → ∀ t : ℝ, 0<t →
    let P := scaled31 (a.F h i) n t
    let R := shape31 h (a.k h i) (a.ν h i) t
    P = a.bk h i n * normBK42 h (a.k h i) (a.ν h i) * R ∧
    P = a.dr h i n * normDr42 h n * R
end Family

def physical (s : Seeds32) (N : ℕ) : Family N where
  F := s.field32 N
  live := s.live32 N
  k h := (Tab s N h).k
  ν h := (Tab s N h).ν
  odd h := (Tab s N h).odd
  bk h := (fixedCols42 s N h).bk
  dr h := (fixedCols42 s N h).dr
  cut := rows s N

theorem certify (d : Ready42 s) (sf : Squarefree N) : (physical s N).Valid where
  member := d.basis.member N sf
  gram := d.basis.gram N sf
  total := d.basis.total N sf
  eigen := d.cusp sf
  range_ok h := (Tab s N h).admissible
  window h _ u := Columns42.height (B:=Tab s N h) u
  common h i hi n hn t ht := by
    have b := (fixedCols42 s N h).projectionB i hi n hn t ht
    have c := (fixedCols42 s N h).projectionD i hi n hn t ht
    simp only [fixedCols42,canonical42,one_mul] at b c
    exact ⟨b,c⟩

theorem hol_constant {k : ℝ} (hk : 1 < k) :
    (2*π^2/(k-1)) * (2/π) * Real.Gamma k = 4*π*Real.Gamma (k-1) := by
  have e := Real.Gamma_add_one (show k-1 ≠ 0 by linarith)
  rw [sub_add_cancel] at e
  rw [e]
  field_simp [show k-1 ≠ 0 by linarith]
  <;> ring
end MX96
