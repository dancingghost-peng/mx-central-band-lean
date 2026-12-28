import Price78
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
open MX77 (burden dualprice)
open MX76 (U slack76 environs)
theorem neglectP (A : ℝ) (e : MX76.Env H 0) (hl : H ≤ X) (hu : X < 2*H)
    (hsu : P ⊆ Ico 1 X) (hg : (P.card:ℝ) ≤ X * logScale H^(-(2*A+100))) :
    U H (∑ n ∈ P, burden X n) 1 (-A) := by
  have hn := e.room.big
  have hx : 1<X := by omega
  have h1 := e.xup hu
  have h2 := ((e.c (exp_pos _).le e.ew).mul (e.logplus hu)).down (MX75.pos_stock X).le
    (MX75.upper_mass hx)
  have h3 := e.c (by norm_num : (0:ℝ) ≤ 4)
    (by linarith [add_one_le_exp (4:ℝ),e.ew] : (4:ℝ) ≤ MX76.G76)
  have h4 : U H ((P).card:ℝ) 1 (slack76 + -(2*A+100)) :=
    (h1.mul (show U H (logScale H^(-(2*A+100))) 0 (-(2*A+100)) from
      ⟨e.room,by have := e.room.pos;positivity,by rw [Real.rpow_zero,one_mul]⟩)).relax
      (by norm_num) le_rfl |>.down (Nat.cast_nonneg _) hg
  have he := (h4.mul (h3.mul (h1.mul (h2.npow 63)))).down (sq_nonneg _)
    (burden_bound (P:=P) (X:=X) hsu)
  have hp : 0 ≤ ∑ n ∈ P, burden X n :=
    sum_nonneg (fun _ _ => by unfold burden MX53.tau;positivity)
  have hf := he.pow (1/2) (by norm_num)
  rw [←Real.sqrt_eq_rpow,Real.sqrt_sq hp] at hf
  exact hf.relax (by norm_num) (by norm_num [slack76];linarith)

def taxP (X : ℕ) (P Q : Finset ℕ) :=
  ∑ n ∈ P, MX53.tau n^2 * ∑ q ∈ Q, |residue X q n|

theorem load_boundP (hsu : P ⊆ Ico 1 X) (hs : Q ⊆ Icc 1 X) :
    taxP X P Q ≤ (1+2*(1+log X)^2)* ∑ n ∈ P, burden X n := by
  rw [taxP,mul_sum]
  exact sum_le_sum fun _ h => dualprice (hsu h) hs

theorem taxP_le (A : ℝ) (e : MX76.Env H 0) (hl : H ≤ X) (hu : X < 2*H)
    (hsu : P ⊆ Ico 1 X) (hg : (P.card:ℝ) ≤ X * logScale H^(-(2*(A+4)+100)))
    (hs : Q ⊆ Icc 1 X) : taxP X P Q ≤ H / logScale H^A := by
  have hm := neglectP (A+4) e hl hu hsu hg
  have ho : MX76.U H 1 0 0 := ⟨e.room,zero_le_one,by simp⟩
  have ht := e.c (by norm_num : (0:ℝ) ≤ 2) MX76.twoG
  have ha := ho.add (ht.mul ((e.logplus hu).npow 2)) e.two
    (by norm_num) (by norm_num : (0:ℝ) ≤ 3) (by norm_num [MX76.slack76])
  have hf := ((ha.mul hm).relax (by norm_num : (0:ℝ)+1=1)
    (by norm_num [MX76.slack76];linarith :
      (3:ℝ)+MX76.slack76 + -(A+4) ≤ -A)).le
  rw [Real.rpow_one,Real.rpow_neg e.room.pos.le,←div_eq_mul_inv] at hf
  exact (load_boundP hsu hs).trans hf


end MX78
