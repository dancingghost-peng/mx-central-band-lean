import Filter45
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
variable {n m i j p q k : ℕ} {h : Bool} {F G H : Field31} {f g : ℍ → ℂ}

open Module Module.End
open DirichletCharacter
variable {N b l d : ℕ}

variable {a : ℕ → ℂ} {w : ℝ → ℝ}
def smoothed45 (a : ℕ → ℂ) (w : ℝ → ℝ) (Y : ℝ) (M : ℕ) :=
  ∑ b ∈ Finset.range (2*M+1), (w (((b:ℝ)/Y)^2):ℂ)*a b

/-- Fixed incomplete untwisted Dirichlet series. A shifted line and the sum of
its polar terms. No auxiliary prime participates in either constant. -/
structure Shift45 (a : ℕ → ℂ) (w : ℝ → ℝ) where
  pole : ℝ → ℂ
  rem : ℝ → ℂ
  C : ℝ
  pos : 0 < C
  support : ∀ x : ℝ, 4 < x → w x = 0
  move : ∀ Y : ℝ, 1/2 ≤ Y → ∀ M : ℕ, Y ≤ M →
    smoothed45 a w Y M = pole Y + rem Y
  simple : ∀ Y : ℝ, 1/2 ≤ Y → ‖pole Y‖ ≤ C*Y
  line : ∀ Y : ℝ, 1/2 ≤ Y → ‖rem Y‖ ≤ C*Y

theorem Shift45.linear (S : Shift45 a w) (z : a 0 = 0)
    {Y : ℝ} (y : 0 < Y) (M : ℕ) (u : Y ≤ M) :
    ‖smoothed45 a w Y M‖ ≤ 3*S.C*Y := by
  have c := S.pos
  by_cases h : 1/2 ≤ Y
  · rw [S.move Y h M u]
    refine (norm_add_le _ _).trans ?_
    linarith [S.simple Y h,S.line Y h,mul_pos c y]
  have l : smoothed45 a w Y M = 0 := by
    apply sum_eq_zero
    intro b _
    by_cases hb : b = 0
    · simp [hb,z]
    have g : 1 ≤ (b:ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hb)
    have t : 2 < (b:ℝ)/Y := (lt_div_iff₀ y).mpr (by linarith)
    rw [S.support _ (by nlinarith),Complex.ofReal_zero,zero_mul]
  rw [l,norm_zero]; positivity

theorem mask45 (S : Shift45 a w)
    (N : ℕ) (hn : 0 < N) (d : ℕ) (hd : 0 < d) :
    (∑ b ∈ Finset.range (2*N+1), (w (((b:ℝ)/N)^2):ℂ) *
      (if d ∣ b then a (b/d) else 0)) = smoothed45 a w (N/(d:ℝ)) N := by
  let f := fun b : ℕ => (w (((b:ℝ)/N)^2):ℂ) * (if d ∣ b then a (b/d) else 0)
  let T := (Finset.range (2*N+1)).filter fun j => d*j ≤ 2*N
  have eq : (Finset.range (2*N+1)).filter (d ∣ ·) = T.image (fun j => d*j) := by
    ext b
    simp only [Finset.mem_filter,Finset.mem_range,Finset.mem_image,T]
    constructor
    · rintro ⟨h,⟨j,rfl⟩⟩
      have : j ≤ d*j := Nat.le_mul_of_pos_left j hd
      exact ⟨j,⟨by omega,by omega⟩,rfl⟩
    rintro ⟨j,⟨_,hj⟩,rfl⟩
    exact ⟨by omega,dvd_mul_right _ _⟩
  have sub : (∑ b ∈ Finset.range (2*N+1), f b) =
      ∑ b ∈ (Finset.range (2*N+1)).filter (d ∣ ·), f b := by
    symm
    refine sum_subset (filter_subset _ _) ?_
    intro b hb e
    have m : ¬d ∣ b := fun v => e (mem_filter.mpr ⟨hb,v⟩)
    simp [f,m]
  rw [sub,eq,sum_image (by
    intro i _ j _ he; exact Nat.eq_of_mul_eq_mul_left hd he)]
  have l (j : ℕ) : (j:ℝ) / (N/(d:ℝ)) = ↑(d*j:ℕ) / (N:ℝ) := by
    rw [div_div_eq_mul_div,Nat.cast_mul,mul_comm]
  unfold smoothed45
  symm
  rw [← Finset.sum_subset (s₁:=T) (filter_subset _ _) (by
    intro j hj h
    have m : 2*N < d*j := lt_of_not_ge fun v => h (mem_filter.mpr ⟨hj,v⟩)
    have a1 : 2 < ↑(d*j:ℕ) / (N:ℝ) := (lt_div_iff₀ (by positivity)).mpr (by exact_mod_cast m)
    rw [l,S.support _ (by nlinarith),Complex.ofReal_zero,zero_mul])]
  apply sum_congr rfl
  intro j _
  simp [f,l,Nat.mul_div_cancel_left _ hd]

end Spec
end Estimate
end MX19
