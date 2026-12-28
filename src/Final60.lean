import Count60
import Original60
open Finset Filter
noncomputable section
namespace MX60
open MX59 MX49
open MX MX18 MX19 MX19.Estimate MX19.Estimate.Spec MX58
open scoped FourierTransform ContDiff Classical SchwartzMap
open Real MeasureTheory FourierTransform
set_option autoImplicit false
set_option maxHeartbeats 5400000
set_option maxRecDepth 18000

open MX48
variable {H i d W R X : ℕ} (f : MX57.Frame H i d)

variable {C : Finset ℕ}

theorem row_data (h : Slow H) (hw : 0 < W) (κ : Key)
    (hx : H ≤ X) (hu : X < 2*H) (a : Auxiliary H i d R X C)
    (hR : R ≤ J H i) (hc : ∀ c ∈ C, (c:ℝ) ≤ speed H) :
    let s := rowSeven f hw κ hx R C a.prime
    s.Coarse H ∧ (s.S.card:ℝ) ≤ 2*(H:ℝ)^(rowZ H i) ∧
    (s.R:ℝ) ≤ (H:ℝ)^(rowZ H i) := by
  intro s
  have hh : 2 ≤ H := by have := f.big;omega
  have hk : (K H i).n ≤ H := (Nat.le_mul_of_pos_right _ f.jp).trans
    ((Nat.le_mul_of_pos_left (N H i).n (M H i).pos).trans (MX57.volume f))
  have hj := MX57.Jle f
  have ha : s.S ⊆ Icc 1 (2*J H i) := by
    intro j h
    exact mem_Icc.mpr ⟨(s.short _ h).1.pos,
      (MX49.axis (H:=H) (i:=i) (hw:=hw) (X:=X) (κ:=κ) h).span.2.2.le⟩
  rw [row_j f]
  refine ⟨⟨h,hu.le.trans (by rw [sq];exact Nat.mul_le_mul_right _ hh),hk,hR.trans hj,
    show firstCut H i d ≤ H by have := f.first_info.2.2.2.2;omega,?_,hc⟩,?_,Nat.cast_le.mpr hR⟩
  · intro j h
    exact (mem_Icc.mp (ha h)).2.trans (by rw [sq];exact Nat.mul_le_mul hh hj)
  · apply (Nat.cast_le.mpr (card_le_card ha)).trans
    simp

theorem row60 :
    ∃ C₀ D : ℝ, 0 ≤ C₀ ∧ 0 ≤ D ∧ ∀ᶠ H : ℕ in atTop,
      ∀ {i d X W R : ℕ} {C : Finset ℕ} (f : MX57.Frame H i d) (hw : 0 < W)
        (κ : Key) (hx : H ≤ X) (_ : X < 2*H) (a : Auxiliary H i d R X C)
        (_ : MX57.Good H i) (_ : R ≤ J H i) (_ : ∀ c ∈ C, (c:ℝ) ≤ speed H),
      let s := rowSeven f hw κ hx R C a.prime
      s.Original H →
      ‖s.expanded‖ ≤ C₀*(H:ℝ)^(-save)*reference (nomQ H)
        (nomK H (rowF f) (rowZ H i)) ((H:ℝ)^(rowZ H i)) + D/(H:ℝ)^32 := by
  obtain ⟨C₀,D,hc',hd,h⟩ := main60
  refine ⟨C₀,D,hc',hd,?_⟩
  filter_upwards [h,slow] with H h slowH
  intro i d X W R C f hw κ hx hu a hg hR hc s spec
  obtain ⟨ha,hs,hr'⟩ := row_data f slowH hw κ hx hu a hR hc
  let o := s.makeBasis ha spec
  obtain ⟨hr,hup,hz,hk⟩ := margins f
  exact h s (row_checks f slowH.large hw κ hx hu a hg o)
    (s.makeCounts ha hs hr') o (nominal (by have := f.big;omega)) hr hup hz hk

end MX60
