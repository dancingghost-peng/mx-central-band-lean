import Active84

open Finset Filter
noncomputable section
namespace MX84
open MX Real MX83
open MX19
open MX48 (Ax moduli bands band Qs low tile oriented Perm cut rough)
open MX77 (m0 breadth)
open MX55 (size)
open scoped FourierTransform ComplexConjugate Classical
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 20000
variable {H X M N m n p q r g t a b k s w v l u i j d W : ℕ}
variable {P Q S : Finset ℕ} {G A B U : ℝ}
variable {e : Ax} {y x : Four} {δ : Bool} {hw : 0<W} {κ : Key}

open MX50 (width)
theorem point (hx : x ∈ support H X e δ l)
    (hs : size3 e δ ≤ H) :
    0 < x.prod ∧ x.prod ≤ 8*H ∧ rough (cut H) x.prod := by
  obtain ⟨hm,hp,hn,hv,_⟩ := supp_iff.mp hx
  have hm' : x.u<2*m0 e := (mem_Ico.mp (mem_filter.mp hm).1).2
  have hp' : x.j<2*jBase e := (mem_Ico.mp (mem_filter.mp hp).1).2
  have hn₀ := (mem_filter.mp hn).1
  have hn' := (half_inside δ hn₀).2
  obtain ⟨hk,_,_,hr⟩ := k_limits (mem_filter.mp hn₀).1
  have h₁ := (mem_filter.mp hm).2.1
  have h₂ := (mem_filter.mp hp).2.1
  rw [Four.prod,hv,mul_one]
  refine ⟨by positivity,?_, MX53.rough_prod
    (MX53.rough_prod hr (mem_filter.mp hp).2.2) (mem_filter.mp hm).2.2⟩
  exact (Nat.mul_le_mul (Nat.mul_le_mul hn'.le hp'.le) hm'.le).trans
    ((show 2*kBase e δ*(2*jBase e)*(2*m0 e) = 8*size3 e δ by unfold size3;ring).le.trans
      (Nat.mul_le_mul_left _ hs))

theorem fibre84 (a : MX53.Room H) (hs : size3 e δ ≤ H)
    (hn : n ∈ (support H X e δ l).image Four.prod) :
    (((support H X e δ l).filter (fun x => x.prod=n)).card:ℝ) ≤ MX53.B^3 := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hn
  obtain ⟨hp,hu,hr⟩ := point hx hs
  have hh : 10 ≤ H := by exact_mod_cast (MX54.high_room a).2.1
  have h3 : x.prod ≤ H^3 := hu.trans (by rw [pow_succ]; exact Nat.mul_le_mul_right H (by nlinarith))
  have h := MX53.few (by exact_mod_cast (show 1 < H from a.big)) hp h3 hr
  apply (Nat.cast_le.mpr (MX55.fiber_three _ hp)).trans
  rw [Nat.cast_pow]
  exact pow_le_pow_left₀ (by positivity) h _

theorem cap84 (a : MX53.Room H) (hs : size3 e δ ≤ H) (X l : ℕ) (hw : 0<W) :
    ((grid H X e δ l hw).cap:ℝ) ≤ MX53.B^3 := by
  apply (Nat.le_floor_iff (by have := MX53.bp; positivity : 0 ≤ MX53.B^3)).mp
  apply Finset.sup_le
  intro n hn
  exact Nat.le_floor (fibre84 a hs (X:=X) (l:=l) hn)

theorem endpoint (a : MX53.Room H) (hs : size3 e δ ≤ H) (l : ℕ) (hw : 0 < width H)
    (hx : H ≤ X) (hX : X < 2*H) (ht : t ≤ H/2) (hq : Q ⊆ Icc 1 H) :
    (grid H X e δ l hw).endpoint Q X t ≤ 40*MX53.B^3*size H 18 := by
  let g := grid H X e δ l hw
  have hw' : (g.width t:ℝ) ≤ 32*size H (2*18+4) := by
    change (↑(2*(15*t/width H+1)):ℝ) ≤ _
    push_cast
    exact MX55.width_le a ht
  have hb := MX53.bp
  unfold Grid.endpoint
  apply (mul_le_mul (div_le_div_of_nonneg_right (cap84 a hs X l hw) (by norm_num : (0:ℝ) ≤ 4))
    (MX55.short_bound a hx hX hq hw') (by unfold Grid.mainCost;positivity) (by positivity)).trans
  exact le_of_eq (by ring)

end MX84

