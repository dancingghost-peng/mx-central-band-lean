import Cost71
open Finset Filter
noncomputable section
namespace MX71
open MX MX66 MX66G MX66J
open MX48 (Qs)
open scoped FourierTransform Classical
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
variable {H d X q n k j c L : ℕ} {s : MX66.Scene} {r : ℤ}
open MX19.Estimate.Spec Real
variable {i : Shape} {e : MX48.Ax} {u : Bool} {h : ℤ} {t z : UVJ}

theorem center71 (w : Weil42) :
    ∀ᶠ H : ℕ in atTop, ∀ {e : MX48.Ax} {u : Bool} {d X : ℕ},
      Frame H (box e u) d → FloorOK H (box e u) → H ≤ X → X < 2*H →
      ∀ a b : Four, Real.log H^600 * ‖MX70.cross H X d (box e u) (MX69.legs H X e a b u)‖ ≤
          MX69.V (box e u) d := by
  filter_upwards [MX70.strand70 w,eventualSaving,poly_range 1200] with H g hs hL
  intro e u d X f hf hx hu a b
  let i := box e u
  let F := MX69.legs H X e a b u
  have hF : (F.card:ℝ) ≤ i.n.n := by
    apply Nat.cast_le.mpr
    unfold F
    rw [MX69.legs,card_product]
    exact Nat.mul_le_mul (partSize ..) (coreSize ..)
  have he : ((MX70.shortModes H i d).card:ℝ) ≤ 2*MX48.cut H := by
    rw [MX70.shortModes,MX49.Tile.card_freq,Nat.cast_mul,Nat.cast_ofNat]
    have hp : 0 ≤ MX48.cut H := by unfold MX48.cut;positivity
    exact mul_le_mul_of_nonneg_left ((Nat.cast_le.mpr f.first_info.2.2.2.1).trans
      (Nat.floor_le hp)) (by positivity)
  have ht : 0 ≤ lineCost H i d := by unfold lineCost MX50.T;positivity
  have hp : 0 ≤ MX48.cut H := by unfold MX48.cut;positivity
  apply le_trans _ (expense f hs)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold MX70.cross
  refine pool _ (MX69.aux_count H X) (by positivity) (fun c hc => ?_)
  refine pool _ he (by positivity) (fun h hh => ?_)
  have cp := (mem_filter.mp hc).2.1
  rw [MX70.linear70 _ _ _ _ cp]
  refine pool _ hF (by positivity) (fun t ht => pool _ hF (by positivity) (fun z hz => ?_))
  obtain ⟨lt,ut,rt,xt⟩ := labels ht
  obtain ⟨⟨l₁,u₁⟩,l₂,u₂⟩ := mask f hx hu hL.2 hc hz
  exact convex cp ((g f hf hu lt ut rt xt l₁ u₁ hh).trans (fee f ut))
    ((g f hf hu lt ut rt xt l₂ u₂ hh).trans (fee f ut))
end MX71
