import Center73
open Finset Filter
noncomputable section
namespace MX73
open MX MX19 MX19.Estimate 
open MX48 (moduli bands band oriented Perm undo preserve invert tile low cut rough)
open MX55 (active55 tileSum highTile activeTags size routeB routeT routeW sorted55 perm55)
open MX71 (fits hasSingle)
open scoped FourierTransform Classical
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
variable {H d X q n k j c t : ℕ} {e : MX48.Ax} {x : Four}

open MX72 (keep D centralTags pack okP err)
open MX53 (Room tau tn)
open Real
variable {P V Q : Finset ℕ} {v w : ℕ} {B : ℝ}

namespace Shift
variable {A : Finset ℕ} {M N p r : ℕ}


variable {α β : ℕ → ℂ}

theorem center_cost (b : Block H M N A) (hc : clear H M β) (hd : 0 < d)
    (hr : 0 < r) (hp : P ⊆ Icc r (2*r)) (hu : units H d P)
    (ha : ∀ n ∈ A, ‖α n‖ ≤ 1) (hb : ∀ m ∈ Icc M (2*M), ‖β m‖ ≤ 1) (X : ℕ) :
    (∑ p ∈ P, ‖inc M A α β X d p‖) ≤
      (∑ p ∈ P, ‖term M A α β X d p‖) + 16*M*N/((d.totient:ℝ)*r) := by
  have hf := Nat.totient_pos.mpr hd
  apply le_trans (b:=(∑ p ∈ P, ‖term M A α β X d p‖) +
    ∑ _p ∈ P, 4*M*N/((d.totient:ℝ)*r*(r/2:ℝ)))
  · rw [←sum_add_distrib]
    apply sum_le_sum
    intro p h
    obtain ⟨pp,ps,he⟩ := hu p h
    have hpr := (mem_Icc.mp (hp h)).1
    have hpp := pp.two_le
    rw [center b hc hd pp ps he]
    apply (norm_sub_le ..).trans
    apply add_le_add_right
    rw [norm_div,norm_mul,norm_mul,Complex.norm_natCast,Complex.norm_natCast,Complex.norm_natCast]
    have hge : (r/2:ℝ) ≤ ((p-1:ℕ):ℝ) := (div_le_iff₀ (by norm_num)).mpr
      (by exact_mod_cast (show r ≤ (p-1)*2 by omega))
    exact div_le_div₀ (by positivity) (pop_le b ha hb d) (by positivity)
      (mul_le_mul (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hpr) (Nat.cast_nonneg _))
        hge (by positivity) (by positivity))
  apply add_le_add_right
  have he : P.card ≤ 2*r := (card_le_card hp).trans (by rw [Nat.card_Icc];omega)
  rw [sum_const,nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr he) (by positivity :
    0 ≤ 4*M*N/((d.totient:ℝ)*r*(r/2:ℝ)))).trans
  push_cast;apply le_of_eq;field_simp;ring

theorem centered73 (a : Room H) (b : Block H M N A) (hd : 0 < d) (hn : d ≤ N)
    (hr : 0 < r) (hl : d*(2*r) ≤ M*N) (hp : P ⊆ Icc r (2*r))
    (hx : ∀ p ∈ P, X.Coprime (d*p)) (hc : X.Coprime d) (hu : units H d P)
    (ha : ∀ n ∈ A, ‖α n‖ ≤ 1) (hb : ∀ m ∈ Icc M (2*M), ‖β m‖ ≤ 1)
    (hh : clear H M β) :
    ∃ z : ℕ → ℕ → ℂ, (∀ p r, ‖z p r‖ ≤ 1) ∧
      (∑ p ∈ P, ‖inc M A α β X d p‖) ≤
      √(2*(M*(28*MX53.B*T M N d*(5/(r:ℝ)+d/(N:ℝ))) +
        √((6*N^2/(d:ℝ))*energy M N X d P z))) + 16*M*N/((d.totient:ℝ)*r) := by
  obtain ⟨z,hz,hs⟩ := lift73 a b hd hn hr hl hp hx hc hu ha hb
  refine ⟨z,hz,(center_cost b hh hd hr hp hu ha hb X).trans ?_⟩
  apply add_le_add_left
  apply (le_abs_self _).trans
  rw [←Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt hs
end Shift
end MX73
