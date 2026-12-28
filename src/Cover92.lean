import Local92
open MeasureTheory Filter Set Real
open scoped Topology UpperHalfPlane ENNReal ContDiff MatrixGroups ComplexInnerProductSpace Classical
noncomputable section
namespace MX92
open MX91
open MX MX18 MX19 MX19.Estimate MX19.Estimate.Spec CongruenceSubgroup
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
variable {n : ℕ} {sf : Squarefree n}

open Metric
def GoodBall (n : ℕ) (z : ℍ) (r : ℝ) := 0<r ∧ ∃ S : Finset (eff33 n),
  (∀ g, g ∈ S ↔ g • z = z) ∧
  (∀ w ∈ ball z r, ∀ g : eff33 n, g • w ∈ ball z r ↔ g ∈ S)

theorem stable (n : ℕ) (z : ℍ) : ∃ r, GoodBall n z r := by
  obtain ⟨V,v,t,_,S,e,l⟩ := chart n z
  obtain ⟨r,s,q⟩ := Metric.mem_nhds_iff.mp (v.mem_nhds t)
  refine ⟨r,s,S,e,fun w hw g => ⟨fun h => l _ (q hw) g (q h),fun i => ?_⟩⟩
  have a := dd36 g w z
  rw [(e _).mp i] at a
  exact mem_ball.mpr (a.trans_lt (mem_ball.mp hw))

theorem finite_atlas (n : ℕ) {K : Set ℍ} (k : IsCompact K) :
    ∃ (r : ℍ → ℝ) (I : Finset ℍ), (∀ z, GoodBall n z (r z)) ∧
      K ⊆ ⋃ z ∈ I, ball z (r z) := by
  choose r h using stable n
  obtain ⟨I,q⟩ := k.elim_finite_subcover (fun z => ball z (r z))
    (fun _ => isOpen_ball) (fun z _ => mem_iUnion.mpr ⟨z,mem_ball_self (h z).1⟩)
  exact ⟨r,I,h,q⟩

theorem stabilizer_avg {z : ℍ} {r : ℝ} (h : GoodBall n z r) :
    ∃ S : Finset (eff33 n), (∀ g, g ∈ S ↔ g • z = z) ∧ 0 < S.card ∧
      ∀ p : ℍ → ℝ, (∀ w ∉ ball z r, p w = 0) →
        ∀ w ∈ ball z r, fold n p w / S.card = (∑ g ∈ S, p (g • w))/S.card ∧
        ∀ a ∈ S, (∑ g ∈ S, p (g • (a • w)))/S.card = fold n p w / S.card := by
  obtain ⟨_,S,e,b⟩ := h
  refine ⟨S,e,Finset.card_pos.mpr ⟨1,(e 1).mpr (one_smul _ _)⟩,fun p m w t => ?_⟩
  have u {x : ℍ} (t : x ∈ ball z r) := on_chart (fun y hy g => (b y hy g).mp) m t
  refine ⟨by rw [u t], fun a ha => ?_⟩
  rw [←u ((b w t a).mpr ha),orbit n p a w]
end MX92
