import Exit76
open Finset Filter
noncomputable section
namespace MX77
open MX MX19 MX19.Estimate MX19.Estimate.Spec
open MX48 (tile low high Ax oriented Perm moduli bands band)
open MX55 (active55 size)
open MX72 (keep D Central)
open Real
open scoped FourierTransform Classical ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 20000
variable {H d X M N k j U p r t n m l u q v Y R Z w y z W : ℕ}
variable {e : Ax} {x : Four} {B : ℝ} {P Q : Finset ℕ}

open MX73.Shift (clear)
/-- A sharper count for one actual column (as opposed to products up to H^3). -/
theorem few77 {n : ℕ} (hh : (1:ℝ) < H) (hn : 0 < n) (hu : n ≤ H)
    (hr : MX48.rough (MX48.cut H) n) : (n.divisors.card:ℝ) ≤ 2^8 := by
  let Ω := ∑ p ∈ n.primeFactors, n.factorization p
  have hp := zero_lt_one.trans hh
  have h₁ : (MX48.cut H)^Ω ≤ (n:ℝ) := by
    have he : ∏ p ∈ n.primeFactors, (p:ℝ)^(n.factorization p) = (n:ℝ) := by
      have h := Nat.prod_primeFactors_coe_pow_factorization hn.ne'
      rw [← Finset.prod_attach n.primeFactors (fun p => (p:ℝ)^(n.factorization p))]
      exact_mod_cast h.symm
    apply le_trans _ he.le
    unfold Ω
    rw [←prod_pow_eq_pow_sum]
    apply prod_le_prod (fun p _ => by unfold MX48.cut; positivity)
    exact fun p h => pow_le_pow_left₀ (by unfold MX48.cut; positivity) (hr p h).le _
  have h₂ := h₁.trans (by rw [pow_one];exact_mod_cast hu : (n:ℝ) ≤ (H:ℝ)^1)
  rw [MX48.cut,←rpow_mul_natCast hp.le,←rpow_natCast] at h₂
  have h₃ : (13/100:ℝ)*Ω ≤ ((1:ℕ):ℝ) := by
    by_contra! hl
    exact h₂.not_gt (rpow_lt_rpow_of_exponent_lt hh hl)
  have h₄ : Ω ≤ 8 := by exact_mod_cast (by push_cast at h₃;linarith : (Ω:ℝ) ≤ 8)
  apply le_trans _ (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) h₄)
  unfold Ω
  rw [Nat.card_divisors hn.ne',Nat.cast_prod,←prod_pow_eq_pow_sum]
  exact prod_le_prod (fun _ _ => Nat.cast_nonneg _)
    (fun p _ => by exact_mod_cast (show n.factorization p+1 ≤ 2^n.factorization p from Nat.lt_two_pow_self))

variable {A C : Finset Four}
def admissible (H : ℕ) (A : Finset Four) :=
  ∀ x ∈ A, Four.prod x ∈ MX72.roughs H
def number (A : Finset Four) (m : ℕ) : ℝ :=
  ((A.filter fun x => Four.prod x=m).card:ℝ)
def multCoeff (A : Finset Four) (m : ℕ) : ℂ :=
  (number A m:ℂ)/(MX53.B:ℂ)

theorem hit (ha : admissible H A) (hm : m ∈ A.image Four.prod) :
    m ∈ MX72.roughs H := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hm
  exact ha _ hx

theorem number_zero (hm : m ∉ A.image Four.prod) : number A m = 0 := by
  have he : (A.filter fun x => Four.prod x=m) = ∅ := by
    ext x; simp only [mem_filter,notMem_empty,iff_false]
    exact fun h => hm (mem_image.mpr ⟨x,h⟩)
  simp [number,he]

theorem few (a : MX53.Room H) (ha : admissible H A) (m : ℕ) :
    number A m ≤ MX53.B := by
  by_cases hm : m ∈ A.image Four.prod
  · obtain ⟨hs,hr⟩ := mem_filter.mp (hit ha hm)
    obtain ⟨hl,hu⟩ := mem_Icc.mp hs
    have hp : 0 < m := hl
    apply (Nat.cast_le.mpr (MX55.fiber_three A hp)).trans
    rw [Nat.cast_pow]
    have hd := few77 (by exact_mod_cast (show 1 < H from a.big)) hp hu hr
    exact (pow_le_pow_left₀ (by positivity) hd 3).trans (by norm_num [MX53.B])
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

theorem compress {Q : Finset ℕ} (hs : A.image Four.prod ⊆ Q) (f : ℕ → ℂ) :
    (∑ x ∈ A, f (Four.prod x)) = ∑ i ∈ Q, (number A i:ℂ)*f i := by
  rw [←sum_fiberwise_of_maps_to (s:=A) (t:=Q) (g:=Four.prod) (fun x h =>
    hs (mem_image_of_mem _ h))]
  apply sum_congr rfl
  intro i _
  unfold number
  rw [Complex.ofReal_natCast,←nsmul_eq_mul,←sum_const]
  exact sum_congr rfl fun x hx => congrArg f (mem_filter.mp hx).2


end MX77
