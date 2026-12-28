import Full59
open Finset Filter
noncomputable section
namespace MX60
open MX59 MX49
open MX MX18 MX19 MX19.Estimate MX19.Estimate.Spec MX58
open scoped FourierTransform ContDiff Classical SchwartzMap
open Real MeasureTheory FourierTransform
set_option autoImplicit false
set_option maxHeartbeats 5400000
set_option maxRecDepth 18000

def base (i : ℕ) : ℝ := (2:ℝ)^i-1/2
def band (m i : ℕ) := (Icc 1 m).filter fun l => Nat.log 2 l = i
def both (m : ℕ) := Icc (-(m:ℤ)) (m:ℤ)
abbrev Dy (m : ℕ) := Fin (Nat.log 2 m + 1)

theorem inside {l i : ℕ} (hl : 0 < l) (he : Nat.log 2 l = i) :
    base i < l ∧ (l:ℝ) ≤ 2*base i := by
  subst i
  have h₁ : (2:ℝ)^Nat.log 2 l ≤ l := by exact_mod_cast Nat.pow_log_le_self 2 hl.ne'
  have h₂ := Nat.lt_pow_succ_log_self (by decide : 1 < 2) l
  rw [pow_succ] at h₂
  have h₃ : (l:ℝ)+1 ≤ (2:ℝ)^Nat.log 2 l * 2 := by exact_mod_cast h₂
  unfold base
  constructor <;> linarith

theorem base_half (i : ℕ) : (1:ℝ)/2 ≤ base i := by
  unfold base; linarith [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n:=i)]

theorem band_ok (m i : ℕ) : Band (band m i) (base i) := by
  refine ⟨by linarith [base_half i],fun l h => ?_⟩
  obtain ⟨hl,he⟩ := mem_filter.mp h
  exact inside (mem_Icc.mp hl).1 he

theorem top_base {m : ℕ} (hm : 0 < m) (i : Dy m) : base i ≤ m := by
  have h : (2:ℕ)^i.val ≤ m := (Nat.pow_le_pow_right (by decide : 0<2)
    (Nat.le_of_lt_succ i.isLt)).trans (Nat.pow_log_le_self 2 hm.ne')
  have : (2:ℝ)^i.val ≤ m := by exact_mod_cast h
  unfold base; linarith

theorem mem_both {m : ℕ} {l : ℤ} :
    l ∈ (both m).erase 0 ↔ 0 < l.natAbs ∧ l.natAbs ≤ m := by
  rw [mem_erase,both,mem_Icc];omega

theorem encode_freq {m i l : ℕ} (n : Bool) (h : l ∈ band m i) :
    direction n l ∈ (both m).erase 0 := by
  obtain ⟨hl,hu⟩ := mem_Icc.mp (mem_filter.mp h).1
  rw [mem_both];cases n <;> simp [direction] <;> omega

theorem sign_unique {n n' : Bool} {l l' : ℕ} (hl : 0 < l) (_hl' : 0 < l')
    (he : direction n l = direction n' l') : n=n' ∧ l=l' := by
  cases n <;> cases n' <;> simp [direction] at * <;> omega

theorem decode_freq {m : ℕ} {l : ℤ} (hl : l ∈ (both m).erase 0) :
    ∃ (n : Bool) (i : Dy m) (a : ℕ), a ∈ band m i ∧ direction n a = l := by
  obtain ⟨hp,hm⟩ := mem_both.mp hl
  refine ⟨decide (l < 0),⟨Nat.log 2 l.natAbs,Nat.lt_succ_of_le (Nat.log_mono_right hm)⟩,
    l.natAbs,mem_filter.mpr ⟨mem_Icc.mpr ⟨hp,hm⟩,rfl⟩,?_⟩
  simp only [direction,decide_eq_true_eq];split <;> omega

def enc {ι : Type} [Fintype ι] (x : ι) := ((Fintype.equivFin ι) x).val
theorem enc_inj {ι : Type} [Fintype ι] : Function.Injective (enc (ι:=ι)) :=
  fun _ _ he => (Fintype.equivFin ι).injective (Fin.ext he)
def dec {ι : Type} [Fintype ι] [Nonempty ι] : ℕ → ι := Function.invFun enc
@[simp] theorem dec_enc {ι : Type} [Fintype ι] [Nonempty ι] (x : ι) : dec (enc x) = x :=
  Function.leftInverse_invFun enc_inj x

end MX60
