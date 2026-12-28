import Uniform74
open Finset Filter
noncomputable section
namespace MX74
open MX MX19 MX19.Estimate MX73.Shift
open MX54 (nearInt)
open Real
open scoped FourierTransform Classical ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 20000
variable {H d X M N p r h k U V w T : ℕ} {P : Finset ℕ}

variable {A C : Finset Two} {m n : ℕ}
def admissible (H : ℕ) (A : Finset Two) :=
  ∀ x ∈ A, times x ∈ MX72.roughs H
def number (A : Finset Two) (m : ℕ) : ℝ :=
  ((A.filter fun x => times x=m).card:ℝ)
def multCoeff (A : Finset Two) (m : ℕ) : ℂ :=
  (number A m:ℂ)/(MX53.B:ℂ)

theorem hit (ha : admissible H A) (hm : m ∈ A.image times) :
    m ∈ MX72.roughs H := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hm
  exact ha _ hx

theorem number_zero (hm : m ∉ A.image times) : number A m = 0 := by
  have he : (A.filter fun x => times x=m) = ∅ := by
    ext x; simp only [mem_filter,notMem_empty,iff_false]
    exact fun h => hm (mem_image.mpr ⟨x,h⟩)
  simp [number,he]

theorem few (a : MX53.Room H) (ha : admissible H A) (m : ℕ) :
    number A m ≤ MX53.B := by
  by_cases hm : m ∈ A.image times
  · obtain ⟨hs,hr⟩ := mem_filter.mp (hit ha hm)
    obtain ⟨hl,hu⟩ := mem_Icc.mp hs
    have hp : 0 < m := hl
    apply le_trans _ (divisors a hp (hu.trans (Nat.le_self_pow (by decide : (3:ℕ) ≠ 0) _)))
    unfold number
    apply Nat.cast_le.mpr
    apply card_le_card_of_injOn Prod.fst
    · intro x hx
      have hd : x.1 ∣ m := ⟨x.2,(mem_filter.mp hx).2.symm⟩
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hd hp,
        (Nat.le_of_dvd hp hd).trans hu⟩,MX72.rough_div hr hd hp⟩,hd⟩
    intro x hx y hy he
    have he1 : x.1*x.2=m := (mem_filter.mp hx).2
    have he2 : y.1*y.2=m := (mem_filter.mp hy).2
    have h0 : 0 < x.1 := Nat.pos_of_dvd_of_pos ⟨x.2,he1.symm⟩ hp
    rw [←he] at he2
    exact Prod.ext he (Nat.eq_of_mul_eq_mul_left h0 (he1.trans he2.symm))
  rw [number_zero hm]
  unfold MX53.B;positivity

theorem coeff_le (a : MX53.Room H) (ha : admissible H A) (m : ℕ) :
    ‖multCoeff A m‖ ≤ 1 := by
  have hp : 0 < MX53.B := by unfold MX53.B;positivity
  rw [multCoeff,norm_div,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
    Real.norm_eq_abs,abs_of_nonneg (by unfold number;positivity : 0 ≤ number A m),
    abs_of_pos hp]
  exact (div_le_one hp).mpr (few a ha m)

theorem clear_coeff (ha : admissible H A) (M : ℕ) : clear H M (multCoeff A) := by
  intro m _ hh
  apply hit ha
  by_contra hn
  exact hh (by simp [multCoeff,number_zero hn])

theorem compress {Q : Finset ℕ} (hs : A.image times ⊆ Q) (f : ℕ → ℂ) :
    (∑ x ∈ A, f (times x)) = ∑ i ∈ Q, (number A i:ℂ)*f i := by
  rw [←sum_fiberwise_of_maps_to (s:=A) (t:=Q) (g:=times) (fun x h =>
    hs (mem_image_of_mem _ h))]
  apply sum_congr rfl
  intro i _
  unfold number
  rw [Complex.ofReal_natCast,←nsmul_eq_mul,←sum_const]
  exact sum_congr rfl fun x hx => congrArg f (mem_filter.mp hx).2

end MX74
