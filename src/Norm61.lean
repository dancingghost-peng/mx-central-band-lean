import Budget61
open Finset
noncomputable section
namespace MX61
open MX MX18 MX19 MX19.Estimate MX19.Estimate.Spec MX48 MX49 MX52A MX59 MX60
open scoped FourierTransform Classical
set_option autoImplicit false
set_option maxHeartbeats 3300000
set_option maxRecDepth 16000

open Filter

def target (s : Scene) (C J : ℕ) : ℝ := C*(s.Q.n:ℝ)*s.K.n*J^2

theorem small {s : Scene} {C J : ℕ} (hc : 0 < C)
    (hs : s.S.card ≤ 2*J) (hp : s.C.card ≤ 2*C)
    (hr : s.R * (C*s.Q.n) ≤ 32*(s.K.n*J)) :
    (2*s.R:ℝ)*s.S.card*per s C ≤
    38400*cap^2*((s.K.n:ℝ)/(C*(s.M.n:ℝ)))*target s C J := by
  have hq := s.Q.pos
  have hm := s.M.pos
  have h0 := cost_pos s
  have h₁ : (s.S.card:ℝ) ≤ 2*J := by exact_mod_cast hs
  have h₂ : (s.C.card:ℝ) ≤ 2*C := by exact_mod_cast hp
  have h₃ : (s.R:ℝ) ≤ 32*((s.K.n:ℝ)*J)/(C*s.Q.n:ℝ) := by
    rw [le_div_iff₀ (by positivity)]
    exact_mod_cast hr
  have h₄ : (s.C.card:ℝ)*(cost s/(C:ℝ)^2) ≤ 2*cost s := by
    have h₅ : 1 ≤ (C:ℝ) := by exact_mod_cast hc
    rw [←mul_div_assoc,div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right (h₂.trans
      (show 2*(C:ℝ) ≤ 2*C^2 by nlinarith)) h0]
  unfold per
  calc
    _ ≤ (2*(32*((s.K.n:ℝ)*J)/(C*s.Q.n:ℝ)))*(2*J)*
         ((2*C:ℝ)*(cost s+2*cost s)) := by gcongr
    _ = _ := by unfold cost wid target;field_simp; ring
/-- The real second square at every physical cell. No input for its zero determinant. -/
theorem normalized61 :
    ∃ C₀ D : ℝ, 0 ≤ C₀ ∧ 0 ≤ D ∧ ∀ᶠ H : ℕ in atTop,
      ∀ {i d X W L : ℕ} (f : MX57.Frame H i d) (hw : 0 < W) (κ : Key)
        (hx : H ≤ X) (_ : X < 2*H) (_ : MX57.Good H i) (_ : 0 < L)
        (hl : 2*(L:ℝ) ≤ speed H),
      let s := rowSeven f hw κ hx (reach H i d L) (bandPrimes X L) (actual_primes f hl X)
      s.Original H →
      s.second ≤ 38400*cap^2*((s.K.n:ℝ)/(L*(s.M.n:ℝ)))*target s L (J H i) +
        (C₀*(H:ℝ)^(-(1/5000:ℝ))*reference (nomQ H)
        (nomK H (rowF f) (rowZ H i)) (J H i) + D/(H:ℝ)^31) := by
  obtain ⟨C₀,D,hc,hd,h⟩ := all61
  refine ⟨C₀,D,hc,hd,?_⟩
  filter_upwards [h] with H h
  intro i d X W L f hw κ hx hu hg hp hl s o
  have hs : s.S.card ≤ 2*J H i := by
    have hh : s.S ⊆ Icc 1 (2*J H i) := fun j hj => mem_Icc.mpr
      ⟨(s.short j hj).1.pos,
        (MX49.axis (show j ∈ shortAxis (cell H i hw X κ) from hj)).span.2.2.le⟩
    exact (card_le_card hh).trans (by rw [Nat.card_Icc];omega)
  have ht : s.C.card ≤ 2*L := by
    have hh : s.C ⊆ Icc 1 (2*L) := fun j hj => mem_Icc.mpr
      ⟨(s.aux j hj).1.pos,(mem_Icc.mp (mem_filter.mp hj).1).2⟩
    exact (card_le_card hh).trans (by rw [Nat.card_Icc];omega)
  have hr : s.R * (L*s.Q.n) ≤ 32*(s.K.n*J H i) :=
    Nat.div_mul_le_self (32*(N H i).n) (L*(Qs d).n)
  exact (h f hw κ hx hu hg hp hl o).trans (add_le_add_left (small hp hs ht hr) _)
#print axioms normalized61
end MX61
