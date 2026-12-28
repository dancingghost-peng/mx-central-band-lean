import PowerRec41
open MeasureTheory Filter Set Real
open scoped Topology UpperHalfPlane ENNReal ContDiff
noncomputable section
namespace MX19
namespace Estimate
namespace Spec
set_option autoImplicit false
set_option maxHeartbeats 900000

open scoped MatrixGroups Modular Pointwise ComplexInnerProductSpace
open CongruenceSubgroup ModularGroup Finset
open scoped Classical
variable {n m i j p q k : ℕ} {h : Bool} {F G H : Field31} {f g : ℍ → ℂ}
open scoped NNReal
variable {T a b r s : ℝ} {z w : ℂ}
variable {ν t : ℝ} {L : ℕ → ℝ}

def Envelope41 (F : Field31) (p : ℕ) (t T : ℝ) :=
  ∀ A : ℝ, T < A → ∃ C : ℝ, 0 < C ∧ ∀ᶠ m : ℕ in atTop,
    ‖powers41 F p t m‖ ≤ C*((m:ℝ)+1)*A^m

theorem Source41.oneRoot (u : Source41 n h k ν F L) (hp : p.Prime)
    (v : ¬ p ∣ n) (ht : 0 < t) (nz : scaled31 F 1 t ≠ 0) (r : 1 ≤ T)
    (b : Envelope41 F p t T) (s : z+w = (L p:ℂ)) (m : z*w = 1) :
    ‖z‖ ≤ T := by
  by_contra! high
  obtain ⟨A,hA,lt⟩ := exists_between high
  obtain ⟨C,pos,d⟩ := b A hA
  have aa : 1 ≤ A := r.trans hA.le
  have a : 0 < A := by linarith
  have n₀ := norm_pos_iff.mpr nz
  apply lt.not_ge
  apply growth41 (C:=(2+‖w‖)*C / ‖scaled31 F 1 t‖) a.le
  obtain ⟨N,q⟩ := eventually_atTop.1 d
  filter_upwards [eventually_ge_atTop (N+1)] with l hl
  cases l with
  | zero => omega
  | succ l =>
    have e := norm_sub_le (powers41 F p t (l+1)) (w*powers41 F p t l)
    rw [u.extract hp v ht s m,norm_mul,norm_pow,norm_mul] at e
    apply le_of_mul_le_mul_right _ n₀
    have q₁ := q (l+1) (by omega)
    have q₂ := (q l (by omega)).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ aa (show l ≤ l+1 by omega)) (by positivity))
    refine e.trans ((add_le_add q₁ (mul_le_mul_of_nonneg_left q₂ (norm_nonneg _))).trans ?_)
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_mul_cancel₀ _ n₀.ne']
    push_cast
    linarith only [show 0 ≤ C*l*A^(l+1) by positivity]

theorem Source41.ofPowers (u : Source41 n h k ν F L) (hp : p.Prime)
    (v : ¬ p ∣ n) (ht : 0 < t) (nz : scaled31 F 1 t ≠ 0) (r : 1 ≤ T)
    (b : Envelope41 F p t T) : Pair41 T (L p) := by
  obtain ⟨z,w,s,m⟩ := rootPair41 (L p)
  exact ⟨z,w,s,m,u.oneRoot hp v ht nz r b s m,u.oneRoot hp v ht nz r b
    ((add_comm _ _).trans s) ((mul_comm _ _).trans m)⟩

theorem Source41.majorant (u : Source41 n h k ν F L) (hp : p.Prime)
    (v : ¬ p ∣ n) (ht : 0 < t) (r : 1 ≤ T) (b : Pair41 T (L p)) (l : ℕ) :
    ‖powers41 F p t l‖ ≤ ‖scaled31 F 1 t‖*((l:ℝ)+1)*T^l := by
  obtain ⟨z,w,s,m,hz,hw⟩ := b
  have a : 0 < T := by linarith
  induction l with
  | zero => simp [powers41]
  | succ l ih =>
    rw [sub_eq_iff_eq_add.mp (u.extract hp v ht s m l)]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_pow,norm_mul]
    refine (add_le_add (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg z) hz _)
      (norm_nonneg _)) (mul_le_mul hw ih (norm_nonneg _) a.le)).trans ?_
    push_cast
    exact le_of_eq (by ring)

theorem Source41.powerIff (u : Source41 n h k ν F L) (hp : p.Prime)
    (v : ¬ p ∣ n) (ht : 0 < t) (nz : scaled31 F 1 t ≠ 0) (r : 1 ≤ T) :
    Pair41 T (L p) ↔ Envelope41 F p t T := by
  refine ⟨fun b A hA => ⟨_,norm_pos_iff.mpr nz,Eventually.of_forall fun l => ?_⟩,
    u.ofPowers hp v ht nz r⟩
  exact (u.majorant hp v ht r b l).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zero_le_one.trans r) hA.le l) (by positivity))

end Spec
end Estimate
end MX19
