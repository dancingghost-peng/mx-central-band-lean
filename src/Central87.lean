import Tail87
open Finset Filter Real
noncomputable section
namespace MX87
open MX
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 4100000
set_option maxRecDepth 18000
variable {H X J b Z : ℕ} {Q P : Finset ℕ}

def long87 (H m : ℕ) : ℝ := (largeDiv (cutoff H) (D87 H) m).card
def pay87 (H Z : ℕ) := 48 * MX75.budgetPhi Z * (loss87 H + 1)
def charge87 (H : ℕ) := ((2*H:ℕ):ℝ) * (1/logScale H^8 * (rcost 2080*(1+log (Y87 H))))

theorem row87 (bt : Brun87) (a : MX53.Room H) (s : MX49.Small H 1) (hX : X ≤ 2*H)
    (hq : Q ⊆ Icc 1 H) (hz : 1 < Z) (hl : 1 ≤ log Z) (hm : log H ≤ Z)
    (hj : 1<J) (hc : MX48.cut H < 2*(J:ℝ))
    (hs : ∀ p ∈ P, p ∈ Ico J (2*J) ∧ p.Prime ∧ b*p < X ∧ (b*p).Coprime X) :
    (∑ p ∈ P, ∑ q ∈ Q, |residue X q (b*p)|) ≤
      J*pay87 H Z + (∑ p ∈ P, long87 H (X-b*p))*loss87 H := by
  have hp := a.pos
  have hu := s.bigR
  have hu' := zero_lt_one.trans hu
  have hD : 0<D87 H := Nat.floor_pos.mpr (one_le_rpow hu.le (by norm_num))
  have hD' : (D87 H:ℝ) ≤ (H:ℝ)^(4/100:ℝ) := Nat.floor_le (by positivity)
  have hd : D87 H ≤ H := by
    exact_mod_cast hD'.trans (rpow_le_self_of_one_le hu.le (by norm_num))
  have gap := room_div s hc hD'
  have hb := small_sum bt a hj hd hz hl hm gap hs
  have h₁ := central_prime (D:=D87 H) bt a hj (by decide : 0<1)
    (gap 1 (mem_Icc.mpr ⟨le_rfl,hD⟩)) hs
  have eq : P.filter (fun p => 1 ∈ shortDiv H X b (D87 H) p) = P := by
    apply filter_true_of_mem
    intro p hv
    have ht := (hs p hv).2.2.1
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl,hD⟩,mem_filter.mpr
      ⟨Nat.mem_divisors.mpr ⟨one_dvd _,(Nat.sub_pos_of_lt ht).ne'⟩,by simp [smooth87]⟩⟩
  rw [eq,Nat.totient_one,Nat.cast_one,inv_one,mul_one] at h₁
  have he : (∑ q ∈ Q, 1/(Nat.totient q:ℝ)) ≤ MX75.budgetPhi Z*(2*logScale H) := by
    simp only [one_div]
    exact (sum_le_sum_of_subset_of_nonneg hq (fun _ _ _ => by positivity)).trans
      (phi87 a hz hl hm (le_refl H))
  have hn : 0 ≤ loss87 H := (exp_pos _).le
  have hpos : 0 ≤ MX75.budgetPhi Z := by
    have : 0 ≤ log Z := by linarith
    unfold MX75.budgetPhi;positivity
  calc
    _ ≤ ∑ p ∈ P, ((((shortDiv H X b (D87 H) p).card:ℝ)+long87 H (X-b*p))*loss87 H +
         MX75.budgetPhi Z*(2*logScale H)) := by
      apply sum_le_sum
      intro p h
      exact (residue_sum Q (hs p h).2.2.1).trans
        (add_le_add (two_parts a (hs p h).2.2.1 hX _) he)
    _ ≤ _ := by
      rw [sum_add_distrib,←sum_mul,sum_add_distrib,sum_const,nsmul_eq_mul]
      refine (add_le_add (mul_le_mul_of_nonneg_right (add_le_add_left hb _) hn)
        (mul_le_mul_of_nonneg_right h₁ (by positivity : 0 ≤ MX75.budgetPhi Z*(2*logScale H)))).trans ?_
      unfold pay87
      apply le_of_eq
      field_simp
      ring

structure Central (H X : ℕ) where
  I : Finset ℕ
  P : ℕ → Finset ℕ
  J : ℕ → ℕ
  b : ℕ → ℕ
  prime : ∀ i ∈ I, 1<J i ∧ MX48.cut H < 2*(J i:ℝ)
  valid : ∀ i ∈ I, ∀ p ∈ P i, p ∈ Ico (J i) (2*J i) ∧ p.Prime ∧
    b i*p < X ∧ (b i*p).Coprime X

namespace Central
variable (A : Central H X)
def axis := A.I.sigma A.P
def shift (r : Σ _ : ℕ, ℕ) := X-A.b r.1*r.2
def fiberCount (m : ℕ) := (A.axis.filter fun r => A.shift r=m).card
def cost (Q : Finset ℕ) :=
   ∑ q ∈ Q, |∑ i ∈ A.I, ∑ p ∈ A.P i, residue X q (A.b i*p)|

theorem once (hX : X ≤ 2*H) {R : ℕ} (hr : ∀ m ∈ Icc 1 (2*H), A.fiberCount m ≤ R)
    (a : MX53.Room H) (s : MX49.Small H 1) :
    ∑ i ∈ A.I, ∑ p ∈ A.P i, long87 H (X-A.b i*p) ≤ R * charge87 H := by
  have hi (r) (h : r ∈ A.axis) : A.shift r ∈ Icc 1 (2*H) := by
    obtain ⟨hu,he⟩ := mem_sigma.mp h
    have ht := (A.valid _ hu _ he).2.2.1
    exact mem_Icc.mpr ⟨Nat.sub_pos_of_lt ht,(Nat.sub_le _ _).trans hX⟩
  rw [sum_sigma' A.I A.P (fun i p => long87 H (X-A.b i*p))]
  change (∑ r ∈ A.axis, long87 H (A.shift r)) ≤ _
  rw [←sum_fiberwise_of_maps_to (g:=A.shift) hi]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (actual_tail a s) (Nat.cast_nonneg R))
  rw [mul_sum]
  apply sum_le_sum
  intro m hm
  have he (x) (h : x ∈ A.axis.filter fun r => A.shift r=m) :
      long87 H (X-A.b x.1*x.2) = long87 H m := congrArg _ (mem_filter.mp h).2
  change ∑ x ∈ A.axis.filter (fun r => A.shift r=m), long87 H (X-A.b x.1*x.2) ≤ _
  rw [sum_congr rfl he,sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hr _ hm)) (by unfold long87;positivity)

theorem price (bt : Brun87) (a : MX53.Room H) (s : MX49.Small H 1) (hX : X ≤ 2*H)
    (hq : Q ⊆ Icc 1 H) (hz : 1 < Z) (hl : 1 ≤ log Z) (hm : log H ≤ Z)
    {R : ℕ} (hr : ∀ m ∈ Icc 1 (2*H), A.fiberCount m ≤ R) :
    A.cost Q ≤ (∑ i ∈ A.I, (A.J i:ℝ))*pay87 H Z + R*charge87 H*loss87 H := by
  calc
    _ ≤ ∑ q ∈ Q, ∑ i ∈ A.I, ∑ p ∈ A.P i, |residue X q (A.b i*p)| := by
      apply sum_le_sum
      intro q _
      exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun _ _ => abs_sum_le_sum_abs _ _)
    _ ≤ ∑ i ∈ A.I, ((A.J i:ℝ)*pay87 H Z + (∑ p ∈ A.P i, long87 H (X-A.b i*p))*loss87 H) := by
      rw [sum_comm]
      apply sum_le_sum
      intro i hi
      rw [sum_comm]
      exact row87 bt a s hX hq hz hl hm (A.prime i hi).1 (A.prime i hi).2 (A.valid i hi)
    _ ≤ _ := by
      rw [sum_add_distrib,←sum_mul,←sum_mul]
      exact add_le_add_right (mul_le_mul_of_nonneg_right (A.once hX hr a s) (exp_pos _).le) _
end Central
end MX87
#print axioms MX87.Central.price
