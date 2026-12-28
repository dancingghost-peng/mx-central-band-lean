import Cartesian19
open Finset
noncomputable section
namespace MX19
set_option autoImplicit false
set_option maxHeartbeats 2000000

open MX

def units (q : ℕ) := (range q).filter (fun y => y.Coprime q)
def err (C : Finset Four) (q y : ℕ) :=
  ∑ i ∈ C.image inn, residue y q (times i)
def density (C : Finset Four) (X q m : ℕ) :=
  ∑ y ∈ units q, if y*m % q = X%q then err C q y ^ 2 else 0

theorem nonneg_density (C : Finset Four) (X q m : ℕ) :
    0 ≤ density C X q m :=
  sum_nonneg (fun _ _ => by split <;> positivity)

theorem diff_density (C : Finset Four) {X q m : ℕ} (hq : 1 < q) (hx : X.Coprime q) :
    (diff C X q m)^2 = density C X q m := by
  have hn (y : ℕ) (he : y*m % q = X%q) : y.Coprime q ∧ m.Coprime q :=
    Nat.coprime_mul_iff_left.mp (show (y*m).Coprime q from
      (Nat.ModEq.gcd_eq (show y*m ≡ X [MOD q] from he)).trans hx)
  by_cases hm : m.Coprime q
  · obtain ⟨b,_,hb⟩ := Nat.exists_mul_mod_eq_one_of_coprime hm hq
    let y := X*b%q
    have hy : y*m % q = X%q := by
      rw [show y = X*b%q from rfl,Nat.mod_mul_mod,mul_assoc,mul_comm b m,
          ← Nat.mul_mod_mod,hb,mul_one]
    have he : y ∈ units q := mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by omega)),(hn _ hy).1⟩
    have eq (n : ℕ) : n*m % q = X%q ↔ n%q = y%q := by
      rw [← hy]
      exact ⟨fun h => Nat.ModEq.cancel_right_of_coprime hm.symm h,
        fun h => Nat.ModEq.mul_right m h⟩
    have ee : diff C X q m = err C q y := by
      apply sum_congr rfl
      intro i _
      unfold residue
      simp only [Nat.coprime_mul_iff_left,and_iff_left hm,eq]
    rw [ee,density,sum_eq_single_of_mem y he,if_pos hy]
    intro i hi hne
    have hiq := mem_range.mp (mem_filter.mp hi).1
    rw [if_neg]
    intro hit
    have hv := (eq i).mp hit
    rw [Nat.mod_eq_of_lt hiq,Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp he).1)] at hv
    exact hne hv
  · have he (y : ℕ) : y*m % q ≠ X%q := fun h => hm (hn y h).2
    simp [diff,density,residue,he,Nat.coprime_mul_iff_left,hm]

/-- The enlargement is performed on a positive square. No inverse
of X is used on the extra, possibly non-coprime, moduli. -/
structure Cover (C : Finset Four) (Q : Finset ℕ) where
  qs : Finset ℕ
  ms : Finset ℕ
  ψ₀ : ℕ → ℝ
  ψ : ℕ → ℝ
  qsub : Q ⊆ qs
  msub : Mset C ⊆ ms
  qhi : ∀ q ∈ Q, 1 ≤ ψ₀ q
  mhi : ∀ m ∈ Mset C, 1 ≤ ψ m
  qlo : ∀ q ∈ qs, 0 ≤ ψ₀ q
  mlo : ∀ m ∈ ms, 0 ≤ ψ m

variable {C : Finset Four} {Q : Finset ℕ} {X : ℕ}
def dispersion (h : Cover C Q) (X : ℕ) :=
  ∑ q ∈ h.qs, h.ψ₀ q * ∑ y ∈ units q, err C q y ^ 2 *
    ∑ m ∈ h.ms, if y*m % q = X%q then h.ψ m else 0

theorem enlarge (h : Cover C Q) (hq : ∀ q ∈ Q, 1 < q ∧ X.Coprime q) :
    energy C X Q ≤ dispersion h X := by
  have he : dispersion h X =
      ∑ w ∈ h.qs ×ˢ h.ms, (h.ψ₀ w.1*h.ψ w.2)*density C X w.1 w.2 := by
    rw [dispersion,sum_product]
    apply sum_congr rfl
    intro q _
    simp only [mul_sum,density]
    rw [sum_comm]
    apply sum_congr rfl
    intro m _
    apply sum_congr rfl
    intro y _
    split <;> ring
  rw [he]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (s:=pairSet C Q) (product_subset_product h.qsub h.msub) ?_)
  · apply sum_le_sum
    rintro ⟨q,m⟩ hw
    obtain ⟨ha,hb⟩ := mem_product.mp hw
    rw [diff_density C (hq q ha).1 (hq q ha).2]
    exact le_mul_of_one_le_left (nonneg_density _ _ _ _) (one_le_mul_of_one_le_of_one_le
      (h.qhi _ ha) (h.mhi _ hb))
  · rintro ⟨q,m⟩ hw _
    obtain ⟨ha,hb⟩ := mem_product.mp hw
    exact mul_nonneg (mul_nonneg (h.qlo _ ha) (h.mlo _ hb)) (nonneg_density _ _ _ _)
end MX19
