import Setup
namespace MX19
set_option autoImplicit false
set_option maxHeartbeats 1200000

/-- The entire closed outer envelope, not a grid. -/
structure Box (t z b v : ℝ) : Prop where
  total : t+z+b+v = 1
  lo : 13/100 ≤ t
  loJ : 2399/10000 ≤ z
  loK : 2726/10000 ≤ b
  hiK : b ≤ 3151/10000
  jk : z ≤ b
  kv : b ≤ v

noncomputable def loss (z f : ℝ) : ℝ :=
  max (3*z/2 + f/2 - 1/2) (3*z/2 - 1/2 + 7/64*(f+z)) +
    max (1/4-z) 0 + max (2*f-z/2) 0

variable {t z b v : ℝ}

theorem lengths (box : Box t z b v) :
    let f := z+b-1/2
    z ≤ 29/100 ∧ 1/80 ≤ f ∧ f ≤ 2/25 ∧ 1849/10000 ≤ z-f ∧ 4*f-z ≤ 3/100 := by
  rcases box with ⟨h,h₁,h₂,h₃,h₄,h₅,h₆⟩
  dsimp
  refine ⟨?_,?_,?_,?_,?_⟩ <;> linarith

/-- Exact maximum in (9), including the two positive parts. -/
theorem loss_bound (box : Box t z b v) :
    loss z (z+b-1/2) ≤ -61/6400 := by
  obtain ⟨hz,_,hf,_,hw⟩ := lengths box
  unfold loss
  simp only [max_def]
  split_ifs <;> linarith

theorem sharp : Box (13/100) (29/100) (29/100) (29/100) ∧
    loss (29/100) (2/25) = -61/6400 := by
  constructor
  · constructor <;> norm_num
  · norm_num [loss, max_def]

theorem other_branches (box : Box t z b v) :
    let f := z+b-1/2
    7/64 + 3*f/2-z ≤ -481/10000 ∧
    7/64 - (13:ℝ)/100 ≤ -33/1600 ∧
    3*f-z ≤ -1/20 ∧
    3*f-b/2-13/100 ≤ -7/200 ∧
    f + (z+b)/2 - 1/2 ≤ -13/100 := by
  rcases box with ⟨h,h₁,h₂,h₃,h₄,h₅,h₆⟩
  dsimp
  refine ⟨?_,?_,?_,?_,?_⟩ <;> linarith

theorem short_axis {ν : ℝ} (h : ν ≤ 13/100) :
    -1 + 7/32 + 6*ν ≤ -1/800 := by linarith

theorem auxiliary {a z : ℝ} (hz : z ≤ 24/100) (h : a + 3*z ≤ 128/100) :
    7/64 + 3*z/2 + (a-1/2)/2 - 1/2 ≤ -1/1600 ∧
    7/64 + (3/2+7/64)*z - 1/2 ≤ -7/1600 := by
  constructor <;> linarith
end MX19
