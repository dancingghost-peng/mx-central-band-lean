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

open Finset
variable {q : ℕ} {hol : Bool} (a : Modes31 q hol)
def envelope (j : ℕ) : ℝ := (3/4:ℝ)^j / ((2:ℝ)^j)^2

theorem weighted_square {C : ℝ} (d : a.D47 C (allowance 1)) {n : ℕ} (hn : 0 < n) :
    Summable fun i => envelope (a.height32 i) * ‖a.rho i n‖^2 := by
  obtain ⟨B,hB,h⟩ := a.column32 d hn
  have g := (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 3/4) (by norm_num)).mul_left B
  apply summable_of_sum_le (c:=∑' j : ℕ, B * (3/4:ℝ)^j) (fun i => by unfold envelope;positivity)
  intro s
  have hfin (j : ℕ) :
      ∑ i ∈ s, (if a.height32 i = j then envelope j * ‖a.rho i n‖^2 else 0)
        ≤ B*(3/4:ℝ)^j := by
    rw [← sum_filter,← mul_sum]
    let t := s.filter (fun i => a.height32 i = j)
    have hsub : ∑ i ∈ t, ‖a.rho i n‖^2 ≤ ∑ i ∈ a.capSet (4*2^j), ‖a.rho i n‖^2 := by
      rw [← sum_subset (show t ∩ a.capSet (4*2^j) ⊆ t from Finset.inter_subset_left) (f:=fun i => ‖a.rho i n‖^2)
        (by
          intro i hi hout
          have he := (mem_filter.mp hi).2
          have hh : ¬ a.live i := fun e =>
            hout (Finset.mem_inter.mpr ⟨hi,he ▸ a.cap32 e⟩)
          simp [Modes31.rho,hh])]
      exact sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right (fun _ _ _ => sq_nonneg _)
    apply (mul_le_mul_of_nonneg_left (hsub.trans (h j)) (by unfold envelope;positivity : 0 ≤ envelope j)).trans
    exact le_of_eq (by unfold envelope;field_simp)
  let v := s.image a.height32
  apply le_trans _ (g.sum_le_tsum v (by intro j _;positivity))
  apply le_trans _ (sum_le_sum (s:=v) (fun j _ => hfin j))
  rw [sum_comm]
  apply le_of_eq
  apply sum_congr rfl
  intro i hi
  have hi' : a.height32 i ∈ v := Finset.mem_image_of_mem _ hi
  simp [hi']



abbrev height (s : Seeds32) (N : ℕ) (h : Bool) (i : ℕ) :=
  (Tab s N h).modes.height32 i
def Small (s : Seeds32) (N : ℕ) (h : Bool) (w : Tag → ℂ) :=
  ∃ A : ℝ, 0 ≤ A ∧ ∀ i, s.live32 N h i → height s N h i ≠ 0 →
    ‖w (key s N h i)‖ * ((2:ℝ)^height s N h i)^2 ≤ A*(3/4:ℝ)^height s N h i

theorem lift_bound {w : Tag → ℂ} (v : Small s N h w) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ i, s.live32 N h i →
       ‖w (key s N h i)‖ ≤ D * envelope (height s N h i) := by
  obtain ⟨A,g,d⟩ := v
  let S := rows s N h 4
  let B := ∑ j ∈ S, ‖w (key s N h j)‖
  have p : 0 ≤ B := sum_nonneg fun _ _ => norm_nonneg _
  refine ⟨A+B,add_nonneg g p, fun j e => ?_⟩
  by_cases k : height s N h j = 0
  · have t : j ∈ S := by
      have l := (Tab s N h).modes.cap32 (i:=j) e
      change j ∈ rows s N h (4*2^height s N h j) at l
      simpa [k] using l
    simp only [k,envelope,pow_zero,one_pow,div_one,mul_one]
    exact (single_le_sum (f:=fun j => ‖w (key s N h j)‖) (fun _ _ => norm_nonneg _) t).trans
        (le_add_of_nonneg_left g)
  rw [envelope,← mul_div_assoc,le_div_iff₀ (by positivity)]
  exact (d j e k).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right p) (by positivity))

theorem budget {w : Tag → ℂ} {C : ℝ} (v : Small s N h w)
    (d : (Tab s N h).modes.D47 C (allowance 1)) : Bound s N h w := by
  intro x hx
  obtain ⟨A,hA,b⟩ := lift_bound v
  have j := (weighted_square (Tab s N h).modes d hx).mul_left A
  refine ⟨_,fun U _ => le_trans ?_ (j.sum_le_tsum (rows s N h U)
    (fun i _ => ?_))⟩
  · refine sum_le_sum fun i hi => ?_
    have t := live hi
    have e : MX90.row s N h i x = (Tab s N h).modes.rho i x := by
      rw [MX90.row,(fixedCols42 s N h).readBK t hx]
      simp [fixedCols42,canonical42]
    rw [MX90.diagonal,e,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (b i t) (sq_nonneg _)
  · unfold envelope;positivity
end MX96
