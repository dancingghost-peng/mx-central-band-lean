import DualLeak77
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
set_option maxHeartbeats 400000
set_option maxRecDepth 20000
variable {H d X M N k j U p r t n m l u q v Y R Z w y z W : ℕ}
variable {e : Ax} {x : Four} {B : ℝ} {P Q : Finset ℕ}

variable {A : Finset Four}

def colsAt (A : Finset Four) (n : ℕ) := A.filter (fun b => Four.prod b ∣ n)
def bigAt (Y D n b : ℕ) := (n/b).divisors.filter (fun d => D<d ∧ d∈(Y+1).smoothNumbers)

theorem cols_count (r : MX53.Room H) (ha : admissible H A) (hn : 0 < n) :
    ((colsAt A n).card:ℝ) ≤ MX53.B * MX53.tau n := by
  have he := sum_fiberwise_of_maps_to (s:=colsAt A n) (t:=n.divisors)
    (g:=Four.prod) (fun i hi => Nat.mem_divisors.mpr ⟨(mem_filter.mp hi).2,hn.ne'⟩)
    (fun _ => (1:ℝ))
  simp only [sum_const,nsmul_eq_mul,mul_one] at he
  rw [←he,mul_comm,MX53.tau,←nsmul_eq_mul,←sum_const]
  apply sum_le_sum
  intro i _
  apply le_trans _ (few r ha i)
  unfold number
  exact Nat.cast_le.mpr (card_le_card (filter_subset_filter
    (fun b : Four => Four.prod b = i) (filter_subset _ _)))

theorem large_at (hn : n ∈ Ico 1 X) {b d D : ℕ} (hb : b ∣ n) (hd : d ∈ bigAt Y D n b) :
    d ∈ n.divisors ∧ n ∈ leak Y D X := by
  obtain ⟨hd,hl,hy⟩ := mem_filter.mp hd
  have he : d ∣ n := dvd_trans (Nat.dvd_of_mem_divisors hd)
    (show n/b ∣ n from ⟨b,(Nat.div_mul_cancel hb).symm⟩)
  obtain ⟨h1,h2⟩ := mem_Ico.mp hn
  exact ⟨Nat.mem_divisors.mpr ⟨he,by omega⟩,mem_filter.mpr ⟨hn,d,
    mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd,(Nat.le_of_dvd h1 he).trans h2.le⟩,
      hy⟩,hl,he⟩⟩

def rowTail (A : Finset Four) (Y D n : ℕ) (f : Four → ℕ → ℝ) :=
  ∑ b ∈ colsAt A n, ∑ d ∈ bigAt Y D n (Four.prod b), f b d

theorem rowbound (r : MX53.Room H) (ha : admissible H A) (hn : n ∈ Ico 1 X)
    (Y D : ℕ) {f : Four → ℕ → ℝ} (hf : ∀ b d, |f b d| ≤ 1) :
    |rowTail A Y D n f| ≤ if n ∈ leak Y D X then MX53.B * MX53.tau n^2 else 0 := by
  by_cases hh : n ∈ leak Y D X
  · rw [if_pos hh,sq,←mul_assoc]
    apply le_trans _ (mul_le_mul_of_nonneg_right (cols_count r ha (mem_Ico.mp hn).1)
      (by unfold MX53.tau;positivity))
    rw [rowTail,←nsmul_eq_mul,←sum_const]
    apply (abs_sum_le_sum_abs ..).trans
    apply sum_le_sum
    intro b hb
    apply (abs_sum_le_sum_abs ..).trans
    apply (sum_le_sum (fun d _ => hf b d)).trans
    rw [sum_const,nsmul_eq_mul,mul_one,MX53.tau]
    exact Nat.cast_le.mpr (card_le_card (fun d hd =>
      (large_at hn (mem_filter.mp hb).2 hd).1))
  rw [if_neg hh,rowTail]
  have he (b : Four) (hb : b ∈ colsAt A n) : bigAt Y D n (Four.prod b) = ∅ :=
    eq_empty_of_forall_notMem fun _ hd => hh (large_at hn (mem_filter.mp hb).2 hd).2
  rw [sum_eq_zero (fun b hb => by rw [he b hb,sum_empty]),abs_zero]
def fullTail (A : Finset Four) (Y D X : ℕ) (Q : Finset ℕ) (f : ℕ → ℕ → Four → ℕ → ℝ) :=
  ∑ q ∈ Q, |∑ n ∈ Ico 1 X, rowTail A Y D n (f q n) * residue X q n|

theorem full_bound (r : MX53.Room H) (ha : admissible H A) (Y D X : ℕ) (Q : Finset ℕ)
    {f : ℕ → ℕ → Four → ℕ → ℝ} (hf : ∀ q n b d, |f q n b d| ≤ 1) :
    fullTail A Y D X Q f ≤ MX53.B * load77 Y D X Q := by
  rw [fullTail,load77,mul_sum]
  apply le_trans (b:=∑ q ∈ Q, ∑ n ∈ Ico 1 X,
    (if n ∈ leak Y D X then MX53.B * MX53.tau n^2 else 0) * |residue X q n|)
  · apply sum_le_sum
    intro q _
    apply (abs_sum_le_sum_abs ..).trans
    apply sum_le_sum
    intro n hn
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (rowbound r ha hn Y D (hf q n)) (abs_nonneg _)
  rw [sum_comm]
  simp only [←mul_sum]
  simp only [ite_mul,zero_mul]
  rw [←sum_filter]
  have he : (Ico 1 X).filter (fun n => n ∈ leak Y D X) = leak Y D X := by
    ext n
    rw [mem_filter]
    exact and_iff_right_of_imp (fun h => (mem_filter.mp h).1)
  rw [he]
  simp only [mul_assoc,mul_sum,le_refl]

theorem signed_tail (Pwr : ℝ) : ∀ᶠ H : ℕ in atTop, ∀ {X : ℕ} {Q : Finset ℕ}
    {A : Finset Four}, H ≤ X → X < 2*H → Q ⊆ Icc 1 X → admissible H A →
    ∀ f : ℕ → ℕ → Four → ℕ → ℝ, (∀ q n b d, |f q n b d| ≤ 1) →
    fullTail A (y0 H) (d0 H) X Q f ≤ H / logScale H^Pwr := by
  filter_upwards [MX53.room53,tail_table (Pwr+1),
    MX76.grow76.eventually (eventually_ge_atTop MX53.B)] with H r h hb
  intro X Q A hl hu hs ha f hf
  apply (full_bound r ha _ _ _ _ hf).trans
  apply (mul_le_mul_of_nonneg_left (h hl hu hs) (by unfold MX53.B;positivity)).trans
  have hp := r.pos
  rw [Real.rpow_add hp,Real.rpow_one]
  rw [←mul_div_assoc,←div_div,div_right_comm]
  exact div_le_div_of_nonneg_right ((div_le_iff₀ hp).mpr (by linarith [mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg H)])) (by positivity)
end MX77
