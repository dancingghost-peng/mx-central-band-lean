import Cut79
open Finset Filter
noncomputable section
namespace MX79
open MX Real
open MX53 (tau tn)
open MX76 (U Env slack76 environs)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 20000
variable {H X M N m n p q r g t a b l u i j d : ℕ}
variable {P Q S : Finset ℕ} {G A B : ℝ} {c f : ℕ → ℝ}

open MX19
def PrimeBand (N b : ℕ) := (Icc N b).filter Nat.Prime
def placed (H t M : ℕ) (P : Finset ℕ) :=
  0<M ∧ M ≤ t ∧ (∀ p ∈ P, Labels.lower H < M*p ∧ M*p ≤ t)
theorem flat (hr : MX53.Room H) (hm : 0<M) (hu : m ≤ M) (ht : t ≤ H/2)
    (hl : Labels.lower H < m*p) (hp : M*p ≤ t) : win H M m = 1 := by
  have hp0 : 0 < (p:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (by
      intro e;rw [e,mul_zero] at hl;omega)
  have hM : 0 < (M:ℝ) := by exact_mod_cast hm
  have hh := hr.pos
  have hd : (H:ℝ)/(logScale H)^20 < (m:ℝ)*p := by
    rw [←Nat.cast_mul]
    exact (Nat.floor_lt (by positivity)).mp hl
  have h1 : 1 ≤ rise H M m := by
    unfold rise
    rw [le_div_iff₀ hM,one_mul]
    apply le_of_mul_le_mul_right _ hp0
    have hq : (M:ℝ)*p ≤ H := by exact_mod_cast (show M*p ≤ H by omega)
    linarith [(div_lt_iff₀ (by positivity : 0 < (logScale H)^20)).mp hd]
  have h2 : 1 ≤ fall M m := by
    unfold fall
    rw [le_sub_comm,div_le_iff₀ hM]
    linarith [(Nat.cast_le.mpr hu : (m:ℝ) ≤ M)]
  rw [win,smoothTransition.one_of_one_le h1,smoothTransition.one_of_one_le h2,mul_one]

theorem extend_area (h : m*p ≤ t) (ht : t ≤ H/2) :
    4*(pad m*p) ≤ 3*H := by
  have hx := Nat.mul_le_mul_right p (show 2*pad m ≤ 3*m by unfold pad;omega)
  rw [mul_assoc,mul_assoc] at hx
  omega

theorem make_window (hr : MX53.Room H) (hx : H ≤ X) (ht : t ≤ H/2)
    (hs : Q ⊆ MX48.moduli H X B) (hn : 0<N) (hb : b ≤ 2*N)
    (hp : (PrimeBand N b).Nonempty) (hw : placed H t M (PrimeBand N b)) :
    Window H X (pad M) N (PrimeBand N b) Q := by
  refine ⟨?_,hn,?_,?_,fun q hq => (mem_filter.mp (hs hq)).2.2.1,?_⟩
  · obtain ⟨p,hp⟩ := hp
    have he := (mem_Icc.mp (mem_filter.mp hp).1).1
    have hu := extend_area (hw.2.2 p hp).2 ht
    have := Nat.mul_le_mul_left (pad M) he
    omega
  · intro p hp
    obtain ⟨hl,hu⟩ := mem_Icc.mp (mem_filter.mp hp).1
    exact mem_Icc.mpr ⟨hl,hu.trans hb⟩
  · intro q hq
    obtain ⟨hl,hu⟩ := mem_Icc.mp (mem_filter.mp (hs hq)).1
    exact mem_Icc.mpr ⟨by omega,hu.trans hx⟩
  intro p hp
  have := extend_area (hw.2.2 p hp).2 ht
  have := hr.big
  omega

end MX79

