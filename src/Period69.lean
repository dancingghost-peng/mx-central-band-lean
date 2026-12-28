import Hit66
import Squarefree66
import Average54
open Finset Filter
noncomputable section
namespace MX69
open MX MX48 MX66G MX66J
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000
open DirichletCharacter
open MX54 (Ch prim LS)


/- Ordered inner labels are never quotiented by the product map. -/
variable {q c : ℕ}
theorem orth69 [NeZero q] (y z : (ZMod q)ˣ) :
    ∑ χ : Ch q, (starRingEnd ℂ) (χ (y : ZMod q)) * χ (z : ZMod q) =
      if y=z then (q.totient:ℂ) else 0 := by
  have he (χ : Ch q) : (starRingEnd ℂ) (χ (y : ZMod q)) = χ (y:ZMod q)⁻¹ := by
    change star (χ (y:ZMod q)) = _
    rw [MulChar.star_apply',MulChar.inv_apply,Ring.inverse_unit,ZMod.inv_coe_unit]
  simp only [he,sum_char_inv_mul_char_eq ℂ y.isUnit,Units.val_inj]

theorem orth_sum [NeZero q] (w : (ZMod q)ˣ → ℝ) :
    (∑ χ : Ch q, ‖∑ y, (w y:ℂ)*χ (y : ZMod q)‖^2) =
    q.totient * ∑ y, w y^2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum,Complex.sq_norm,←Complex.mul_conj,Complex.ofReal_mul,
    Complex.ofReal_natCast,Complex.ofReal_pow]
  have e (χ : Ch q) :
      (∑ y, (w y:ℂ)*χ (y : ZMod q)) * (starRingEnd ℂ) (∑ y, (w y:ℂ)*χ (y : ZMod q)) =
      ∑ y, ∑ z, (w y:ℂ)*w z*((starRingEnd ℂ) (χ (y : ZMod q))*χ (z : ZMod q)) := by
    rw [mul_comm,map_sum,sum_mul]
    apply sum_congr rfl
    intro y _
    rw [map_mul,Complex.conj_ofReal,mul_sum]
    apply sum_congr rfl
    intros
    ring
  simp only [e]
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro y hy
  rw [sum_comm,sum_eq_single_of_mem y hy]
  · rw [←mul_sum,orth69 y y,if_pos rfl]
    ring
  intro z hz hn
  rw [←mul_sum,orth69 y z,if_neg (Ne.symm hn),mul_zero]


def wave (F : Finset UVJ) {q : ℕ} (χ : Ch q) := ∑ t ∈ F, χ (pn t)
def pile (F : Finset UVJ) (q : ℕ) (x : (ZMod q)ˣ) : ℝ :=
  ∑ t ∈ F, if (pn t : ZMod q) = x.val then 1 else 0

theorem pile_wave (F : Finset UVJ) [NeZero q] (χ : Ch q) :
    ∑ x : (ZMod q)ˣ, (pile F q x:ℂ) * χ (x : ZMod q) = wave F χ := by
  simp only [pile,Complex.ofReal_sum,sum_mul,apply_ite (fun t : ℝ => (t:ℂ)),Complex.ofReal_one,
    Complex.ofReal_zero,ite_mul,one_mul,zero_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro t _
  by_cases hu : IsUnit (pn t : ZMod q)
  · rw [sum_eq_single_of_mem hu.unit (mem_univ _)]
    · simp
    intro x _ hne
    exact if_neg fun he => hne (Units.ext (he.symm.trans hu.unit_spec.symm))
  rw [χ.map_nonunit hu]
  apply sum_eq_zero
  intro x _
  apply if_neg
  intro he
  exact hu (he.symm ▸ x.isUnit)

def energy (F : Finset UVJ) (q : ℕ) [NeZero q] :=
  ∑ x : (ZMod q)ˣ, (pile F q x - (∑ y, pile F q y)/(q.totient:ℝ))^2

theorem variance (F : Finset UVJ) (hq : 0 < q) [NeZero q] :
    energy F q =
      (∑ χ ∈ (univ : Finset (Ch q)).erase 1, ‖wave F χ‖^2) / q.totient := by
  have hp : 0 < (q.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq
  have h := orth_sum (q:=q) (pile F q)
  simp only [pile_wave] at h
  have ho : wave F (1 : Ch q) = ((∑ y, pile F q y : ℝ):ℂ) := by
    rw [←pile_wave,Complex.ofReal_sum]
    apply sum_congr rfl
    intro y _
    rw [MulChar.one_apply y.isUnit,mul_one]
  rw [←sum_erase_add _ _ (mem_univ (1 : Ch q)),ho,Complex.norm_real,Real.norm_eq_abs,sq_abs] at h
  rw [eq_div_iff hp.ne']
  simp only [energy,sub_sq,sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,card_univ,
    ZMod.card_units_eq_totient,←sum_mul,←mul_sum]
  rw [eq_sub_of_add_eq h]
  field_simp
  ring

theorem complete [NeZero c] [NeZero q] (F : Finset UVJ) (x : (ZMod q)ˣ) :
    ∑ m : (ZMod q)ˣ, MX65.lifted c q (x*m⁻¹) (pile F (c*q)) = energy F (c*q) := by
  rw [←show (∑ y : (ZMod q)ˣ, MX65.lifted c q y (pile F (c*q))) = energy F (c*q)
    from MX65.first_frequency ..]
  exact sum_bij' (fun m _ => x*m⁻¹) (fun y _ => y⁻¹*x) (by simp) (by simp)
    (by simp [mul_assoc]) (by simp) (by intros;rfl)

theorem parseval [NeZero c] [NeZero q] {X : ℕ} (hx : X.Coprime q) (F : Finset UVJ) (a : ℝ) :
    a/q * ∑ m : (ZMod q)ˣ, MX65.lifted c q (ZMod.unitOfCoprime X hx*m⁻¹) (pile F (c*q)) =
      a/(q*(↑(c*q).totient:ℝ)) * ∑ χ ∈ (univ : Finset (Ch (c*q))).erase 1, ‖wave F χ‖^2 := by
  rw [complete,variance F (NeZero.pos _)]
  ring
end MX69
