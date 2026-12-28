import Bridge89
open Finset Filter Real
noncomputable section
namespace MX89
open MX MX19 MX48 MX53
open scoped Classical Topology
set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 16000
variable {H X q t l n d m p v i j r k N : ℕ} {Q S : Finset ℕ} {B Z : ℝ}

abbrev Main := ℕ → ℕ → ℝ
def front (H : ℕ) (Q : Finset ℕ) (A C D : Main) :=
  3*freeBill H 1 Q A + 2*freeBill H 2 Q C + freeBill H 3 Q D

theorem lower (a : Room H) : Labels.lower H ≤ H/3 := by
  have hp := a.pos
  have h : 3 ≤ logScale H^20 := (by linarith [a.large] : 3 ≤ logScale H).trans
    (le_self_pow₀ a.oneL (by decide))
  have hf : (Labels.lower H:ℝ) ≤ H/logScale H^20 := Nat.floor_le (by positivity)
  have hv := (le_div_iff₀ (by positivity : 0 < logScale H^20)).mp hf
  apply (Nat.le_div_iff_mul_le (by decide : 0<3)).mpr
  exact_mod_cast (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (Labels.lower H))).trans hv

theorem front_bound (B : ℝ) (sw : MX79.SW) (abl : MX83.Positive83) :
    ∀ᶠ H : ℕ in atTop, ∀ X, H ≤ X → X < 2*H → ∀ A C D : Main,
    MX88.frontPeak H X B ≤ front H (moduli H X B) A C D + 6*total*fee H := by
  filter_upwards [transfer B sw abl,room53] with H h a
  intro X hx hu A C D
  let Q := moduli H X B
  have e (t : ℕ) (ht : t ≤ H/2) (hl : Labels.lower H ≤ t) :
      MX86.front H X t Q ≤ front H Q A C D + 6*total*fee H := by
    have h' := fun {j : ℕ} => h (j:=j) hx hu ht hl (Subset.refl Q)
    have h1 := h' (by decide : 1≤1) (by decide : 1≤3) A
    have h2 := h' (by decide : 1≤2) (by decide : 2≤3) C
    have h3 := h' (by decide : 1≤3) (by decide : 3≤3) D
    unfold MX86.front front
    rw [sum_add_distrib,sum_add_distrib,←mul_sum,←mul_sum]
    unfold MX88.normQ at h1 h2 h3
    linarith
  apply max'_le
  intro z hz
  rcases mem_insert.mp hz with rfl|hm
  · apply le_trans _ (e (H/3) (by omega) (lower a))
    unfold MX86.front
    exact sum_nonneg (fun _ _ => by positivity)
  obtain ⟨t,ht,rfl⟩ := mem_image.mp hm
  exact e t (mem_Icc.mp ht).2 ((lower a).trans (mem_Icc.mp ht).1)
end MX89
#print axioms MX89.front_bound
