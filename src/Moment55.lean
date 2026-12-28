import End54
import Tiny48
open Finset Filter
noncomputable section
namespace MX55
open MX MX18 MX19 MX19.Estimate MX48 MX49 MX50 MX53 MX54
open scoped FourierTransform ContDiff Classical
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000
open Real
variable {H W X i d t n : ℕ} {hw : 0 < W} {Q : Finset ℕ} {b : ℝ}

/-- The full width is 2*(15t/W+1), including the rounding error. -/
def size (H k : ℕ) := (H:ℝ)/(logScale H)^k
theorem small_moduli (H X : ℕ) (b : ℝ) : moduli H X b ⊆ Icc 1 H := by
  intro q h
  have := mem_Icc.mp (mem_filter.mp h).1
  exact mem_Icc.mpr ⟨by omega,this.2⟩

theorem sum_phi (a : Room H) (hq : Q ⊆ Icc 1 H) :
    Grid.mainCost Q ≤ 4*(logScale H)^2 := by
  apply (sum_le_sum_of_subset_of_nonneg hq (fun _ _ _ => by positivity :
    ∀ q ∈ Icc 1 H, q ∉ Q → 0 ≤ 1/(q.totient:ℝ))).trans
  apply (totients H).trans
  have hl : 0 ≤ 1+log H := by linarith [a.one]
  exact (pow_le_pow_left₀ hl (show 1+log H ≤ 2*logScale H by linarith [a.lo,a.one]) 2).trans
    (by ring_nf;exact le_rfl)

theorem second (a : Room H) (hx : H ≤ X) (hX : X < 2*H) :
    Grid.div2 X ≤ 32*(H:ℝ)*(logScale H)^4 := by
  have hi : (range X).image (fun n => X-n) ⊆ Icc 1 X := by
    intro n hn
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hn
    have := mem_range.mp hm
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  have hin : Set.InjOn (fun n => X-n) (range X) := by
    intro m hm n hn e
    have := mem_range.mp hm
    have := mem_range.mp hn
    dsimp at e; omega
  change ∑ n ∈ range X, tau (X-n)^2 ≤ _
  rw [←sum_image (f:=fun n => tau n ^ 2) hin]
  apply (sum_le_sum_of_subset_of_nonneg hi (fun _ _ _ => sq_nonneg _)).trans
  apply (moment X).trans
  have hp : 1 ≤ (X:ℝ) := by exact_mod_cast (show 1 ≤ X by have := a.big;omega)
  have he : (X:ℝ) ≤ 2*H := by exact_mod_cast hX.le
  have ht : log X ≤ logScale H := log_le_log (by linarith) he
  apply (mul_le_mul he (pow_le_pow_left₀ (by linarith [log_nonneg hp] : 0 ≤ 1+log X)
    (by linarith [a.oneL] : 1+log X ≤ 2*logScale H) 4) (by positivity) (by positivity)).trans
  ring_nf;exact le_rfl

theorem short_bound (a : Room H) (hx : H ≤ X) (hX : X < 2*H) (hq : Q ⊆ Icc 1 H)
    {k : ℕ} {w : ℝ} (hu : w ≤ 32*size H (2*k+4)) :
    √(w*Grid.div2 X) + w*Grid.mainCost Q ≤ 160*size H k := by
  have hl := a.pos
  have hs : 0 ≤ size H k := by unfold size; positivity
  have he : √(w*Grid.div2 X) ≤ 32*size H k := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    apply (mul_le_mul hu (second a hx hX) (by unfold Grid.div2;positivity)
      (by unfold size;positivity)).trans
    unfold size
    rw [pow_add,mul_comm 2 k,pow_mul]; field_simp; ring_nf; exact le_rfl
  have hm : w*Grid.mainCost Q ≤ 128*size H k := by
    apply (mul_le_mul hu (sum_phi a hq) (by unfold Grid.mainCost;positivity)
      (by unfold size;positivity)).trans
    have h := pow_le_pow_right₀ a.oneL (show k+2 ≤ 2*k+4 by omega)
    apply le_trans (b:=32*((H:ℝ)/(logScale H)^(k+2))*(4*(logScale H)^2))
    · unfold size; gcongr
    unfold size
    rw [pow_add];field_simp;ring_nf;exact le_rfl
  linarith

theorem width_le (a : Room H) (ht : t ≤ H/2) :
    (2:ℝ)*((↑(15*t/width H):ℝ)+1) ≤ 32*size H 40 := by
  have hl := a.pos
  have hl' : (logScale H)^40 ≤ width H := Nat.le_ceil _
  have he : 1 ≤ size H 40 := (one_le_div (by positivity : 0 < (logScale H)^40)).mpr
    ((pow_le_pow_right₀ a.oneL (by decide : 40 ≤ 400)).trans
      (a.drift.trans (high_room a).2.2))
  have hv : (↑(15*t/width H):ℝ) ≤ 15*size H 40 := by
    apply Nat.cast_div_le.trans
    unfold size
    rw [← mul_div_assoc,Nat.cast_mul,Nat.cast_ofNat]
    have ht' : t ≤ H := by omega
    gcongr
  linarith

end MX55
