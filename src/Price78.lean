import Block78
open Finset Filter
noncomputable section
namespace MX78
open MX MX19 MX19.Estimate MX19.Estimate.Spec
open MX48 (tile low high Ax oriented Perm moduli bands band)
open MX55 (active55 size)
open MX72 (keep Central)
open Real
open scoped FourierTransform Classical ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 20000
variable {H d X M N k j D p r t n m l u q v Y R Z w y z W : ℕ}
variable {e : Ax} {x : Four} {B : ℝ} {P Q : Finset ℕ}
open MX77 (m0 n0 J bigAt colsAt freeCost y0 d0 breadth admissible)
open MX48 (cut rough)
variable {A : Finset Four} {a b : Four}
open MX77 (sixth burden dualprice)
open MX76 (step U slack76 environs)
theorem burden_bound (hsu : P ⊆ Ico 1 X) :
    (∑ n ∈ P, burden X n)^2 ≤
    (P.card:ℝ) * (4 * (X * MX75.mass X^63)) := by
  have hs : P ⊆ Icc 1 X := fun n hn =>
    let h := mem_Ico.mp (hsu hn)
    mem_Icc.mpr ⟨h.1,h.2.le⟩
  have ht : (P).image (fun n => X-n) ⊆ Icc 1 X := by
    intro m hm
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hm
    have h := mem_Ico.mp (hsu hn)
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  have h2 := sixth X _ ht
  rw [sum_image (show Set.InjOn (fun n => X-n) ↑(P) from by
    intro n hn m hm he
    have h1 := mem_Icc.mp (hs hn)
    have h2 := mem_Icc.mp (hs hm)
    change X-n = X-m at he
    omega)] at h2
  apply (step _ _).trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply le_trans (b:=∑ n ∈ P, (2 * MX53.tau n^6 + 2 * MX53.tau (X-n)^6))
  · apply sum_le_sum
    intro n _
    unfold burden
    nlinarith [sq_nonneg (MX53.tau n ^ 3 - MX53.tau (X-n)^3)]
  rw [sum_add_distrib,←mul_sum,←mul_sum]
  linarith [sixth X _ hs]

theorem negligible (A : ℝ) : ∀ᶠ H : ℕ in atTop, ∀ X, H ≤ X → X < 2*H →
    U H (∑ n ∈ spoiled (y0 H) X, burden X n) 1 (-A) := by
  filter_upwards [environs 0,tiny_spoiled (2*A+100)] with H e hg
  intro X hl hu
  have hn := e.room.big
  have hx : 1<X := by omega
  have h1 := e.xup hu
  have h2 := ((e.c (exp_pos _).le e.ew).mul (e.logplus hu)).down (MX75.pos_stock X).le
    (MX75.upper_mass hx)
  have h3 := e.c (by norm_num : (0:ℝ) ≤ 4)
    (by linarith [add_one_le_exp (4:ℝ),e.ew] : (4:ℝ) ≤ MX76.G76)
  have h4 : U H ((spoiled (y0 H) X).card:ℝ) 1 (slack76 + -(2*A+100)) :=
    (h1.mul (show U H (logScale H^(-(2*A+100))) 0 (-(2*A+100)) from
      ⟨e.room,by have := e.room.pos;positivity,by rw [Real.rpow_zero,one_mul]⟩)).relax
      (by norm_num) le_rfl |>.down (Nat.cast_nonneg _) (hg X hl hu)
  have he := (h4.mul (h3.mul (h1.mul (h2.npow 63)))).down (sq_nonneg _)
    (burden_bound (P:=spoiled (y0 H) X) (X:=X) (filter_subset _ _))
  have hp : 0 ≤ ∑ n ∈ spoiled (y0 H) X, burden X n :=
    sum_nonneg (fun _ _ => by unfold burden MX53.tau;positivity)
  have hf := he.pow (1/2) (by norm_num)
  rw [←Real.sqrt_eq_rpow,Real.sqrt_sq hp] at hf
  exact hf.relax (by norm_num) (by norm_num [slack76];linarith)

def tax (Y X : ℕ) (Q : Finset ℕ) :=
  ∑ n ∈ spoiled Y X, MX53.tau n^2 * ∑ q ∈ Q, |residue X q n|

theorem load_bound (Y : ℕ) (hs : Q ⊆ Icc 1 X) :
    tax Y X Q ≤ (1+2*(1+log X)^2)* ∑ n ∈ spoiled Y X, burden X n := by
  rw [tax,mul_sum]
  exact sum_le_sum fun _ h => dualprice (mem_filter.mp h).1 hs

theorem tax_table (A : ℝ) : ∀ᶠ H : ℕ in atTop, ∀ {X : ℕ} {Q : Finset ℕ}, H ≤ X →
    X < 2*H → Q ⊆ Icc 1 X → tax (y0 H) X Q ≤ H / logScale H^A := by
  filter_upwards [MX76.environs 0,negligible (A+4)] with H e h
  intro X Q hl hu hs
  have hm := h X hl hu
  have ho : MX76.U H 1 0 0 := ⟨e.room,zero_le_one,by simp⟩
  have ht := e.c (by norm_num : (0:ℝ) ≤ 2) MX76.twoG
  have ha := ho.add (ht.mul ((e.logplus hu).npow 2)) e.two
    (by norm_num) (by norm_num : (0:ℝ) ≤ 3) (by norm_num [MX76.slack76])
  have hf := ((ha.mul hm).relax (by norm_num : (0:ℝ)+1=1)
    (by norm_num [MX76.slack76];linarith :
      (3:ℝ)+MX76.slack76 + -(A+4) ≤ -A)).le
  rw [Real.rpow_one,Real.rpow_neg e.room.pos.le,←div_eq_mul_inv] at hf
  exact (load_bound _ hs).trans hf


end MX78
