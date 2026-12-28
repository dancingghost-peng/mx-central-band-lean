import Height46
open MeasureTheory Filter Set Real
open scoped Topology UpperHalfPlane ENNReal ContDiff
noncomputable section
namespace MX19
namespace Estimate
namespace Spec
set_option autoImplicit false
set_option maxHeartbeats 900000

open scoped MatrixGroups Modular Pointwise ComplexInnerProductSpace
open CongruenceSubgroup ModularGroup Finset
open scoped Classical
open DirichletCharacter
open scoped Real
variable {q m N b : ℕ} {a : ℕ → ℂ} {w : ℝ → ℝ} {B : Expansion45}
def archReg46 (G : ℂ → ℂ) := ∀ α β : ℝ, α ≤ β → β < 0 → Analytic46 G α β
def archH46 (w : ℝ → ℝ) (G : ℂ → ℂ) (σ t : ℝ) :=
  norm46 * (mellin (g46 w) (absc46 (-σ) t) * G (absc46 (-σ) t))
def archLine46 (w : ℝ → ℝ) (G : ℂ → ℂ) (x σ : ℝ) :=
  ∫ t : ℝ, edge46 w G x⁻¹ (-σ) t
variable {G : ℂ → ℂ}

theorem archIntegrable46 (W : Window46 w) (r : archReg46 G)
    {σ : ℝ} (h : 0 < σ) : Integrable (archH46 w G σ) := by
  have i := edgeInt46 W (r (-σ) (-σ) le_rfl (by linarith)) 1
    (y:=0) ⟨by linarith,le_rfl⟩
  have e : archH46 w G σ = MX18.row (edge46 w G 1 (-σ)) 0 := by
    funext t; simp [MX18.row,edge46,mon46,archH46]
  rw [e]
  exact i

theorem archShift46 (W : Window46 w) (r : archReg46 G) (x : ℝ)
    {α β : ℝ} (h : 0 < α) (e : α ≤ β) :
    archLine46 w G x α = archLine46 w G x β := by
  have z := (edgeSlide46 W (r (-β) (-α) (by linarith) (by linarith))
    x⁻¹ (by linarith)).move (by linarith)
  simp only [MX18.row,Complex.ofReal_zero,zero_mul,add_zero] at z
  unfold archLine46
  rw [z]
  apply integral_congr_ae
  filter_upwards with t
  have y : absc46 (-α) (t+↑(-(-α- -β):ℝ)*Complex.I) = absc46 (-β) t := by
    unfold absc46
    push_cast
    linear_combination (β-α)*Complex.I_sq
  rw [edge46,y]
  rfl

theorem archMon46 {x : ℝ} (hx : 0 < x) (σ t : ℝ) :
    mon46 x⁻¹ (absc46 (-σ) t) = ((x^σ:ℝ):ℂ)*wave45 x t := by
  rw [monInverse46,mon46,absc46,Real.rpow_def_of_pos hx,wave45,
    Complex.ofReal_exp,← Complex.exp_add]
  push_cast
  ring_nf

def arch46 (W : Window46 w) (r : archReg46 G) : Arch45 where
  H := archH46 w G
  int _ := archIntegrable46 W r
  W x := if 0 < x then archLine46 w G x 1 else 0
  lines := by
    intro σ h x u
    rcases u.eq_or_lt with z | v
    · rw [← z,if_neg (lt_irrefl _),Real.zero_rpow h.ne',Complex.ofReal_zero,zero_mul]
    have e : archLine46 w G x 1 = archLine46 w G x σ := by
      rcases le_total 1 σ with p|p
      · exact archShift46 W r x one_pos p
      exact (archShift46 W r x h p).symm
    rw [if_pos v,e,archLine46,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with t
    rw [edge46,archMon46 v,archH46]
    ring

end Spec
end Estimate
end MX19
