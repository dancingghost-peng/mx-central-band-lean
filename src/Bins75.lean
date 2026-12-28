import Batch74
import Exit72
open Finset Filter
noncomputable section
namespace MX75
open MX MX19 MX19.Estimate MX19.Estimate.Spec
open MX72 (centralTags)
open MX73 (allowed primes liftD changes old price)
open MX74 (floorSide gap chargeTag Sieve)
open Real
open scoped FourierTransform Classical ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 20000
variable {H d X M N l u R Z r W k t : ℕ} {P : Finset ℕ} {B : ℝ}

def bins (H : ℕ) := range (Nat.log 2 H+1)
def fiber (X d R Z j : ℕ) := (primes X d R Z).filter (fun p => Nat.log 2 p = j)

theorem split (hz : Z ≤ H) (X d R : ℕ) (f : ℕ → ℝ) :
    ∑ p ∈ primes X d R Z, f p = ∑ j ∈ bins H, ∑ p ∈ fiber X d R Z j, f p := by
  refine (sum_fiberwise_of_maps_to (g:=Nat.log 2) (s:=primes X d R Z) (t:=bins H) ?_ f).symm
  intro p hp
  exact mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right
    ((mem_Icc.mp (mem_filter.mp hp).1).2.trans hz)))

theorem sieved (X d R Z j : ℕ) : Sieve X d (2^j) (fiber X d R Z j) := by
  refine ⟨?_,fun _ h => (mem_filter.mp (mem_filter.mp h).1).2⟩
  intro p hp
  obtain ⟨hv,rfl⟩ := mem_filter.mp hp
  refine mem_Icc.mpr ⟨Nat.pow_log_le_self _ (mem_filter.mp hv).2.1.ne_zero,?_⟩
  rw [mul_comm,←pow_succ]
  exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) p).le

theorem location {j : ℕ} (h : (fiber X d R Z j).Nonempty) :
    R ≤ 2*2^j ∧ 2^j ≤ Z := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨h1,h2⟩ := mem_Icc.mp (mem_filter.mp (mem_filter.mp hp).1).1
  obtain ⟨h3,h4⟩ := mem_Icc.mp ((sieved X d R Z j).1 hp)
  exact ⟨h1.trans h4,h3.trans h2⟩

def logCost : ℝ := 1/log 2 + 1
theorem lc : 0 < logCost := by
  have : 0 < log 2 := log_pos (by norm_num)
  unfold logCost;positivity

theorem number (a : MX53.Room H) : ((bins H).card:ℝ) ≤ logCost * logScale H := by
  have hx : (2:ℝ) ≤ H := by exact_mod_cast a.big
  have hc : 0 < log 2 := log_pos (by norm_num)
  have h := a.one
  rw [bins,card_range,Nat.cast_add,Nat.cast_one]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left a.lo lc.le)
  rw [←natFloor_logb_natCast]
  push_cast
  have hv := Nat.floor_le (show 0 ≤ logb 2 H from logb_nonneg (by norm_num) (by linarith))
  unfold logCost
  simp only [logb,div_eq_mul_inv] at hv ⊢
  linarith

theorem tags (a : MX53.Room H) (B : ℝ) :
    ((centralTags H B).card:ℝ) ≤ (logCost * logScale H)^4 := by
  have h : centralTags H B ⊆ MX55.activeTags H :=
    (filter_subset _ _).trans (filter_subset _ _)
  have g : (centralTags H B).card ≤ (bins H).card^4 := by
    rw [bins,card_range]
    exact (card_le_card h).trans (MX55.tag_count H)
  apply (Nat.cast_le (α:=ℝ) |>.mpr g).trans
  rw [Nat.cast_pow]
  exact pow_le_pow_left₀ (by positivity) (number a) 4

theorem harmonic (a : MX53.Room H) (hu : u ≤ H) (X l R Z : ℕ) :
    (∑ d ∈ allowed X l u R Z, 1/(d:ℝ)) ≤ 2*logScale H := by
  have ha := harmonic_le_one_add_log H
  simp only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] at ha
  simp only [one_div]
  apply le_trans _ (ha.trans (by linarith [a.oneL,a.lo]))
  apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => by positivity)
  intro d hd
  exact mem_Icc.mpr ⟨(mem_filter.mp hd).2.1,
    (mem_Icc.mp (mem_filter.mp hd).1).2.trans ((Nat.div_le_self ..).trans hu)⟩

end MX75
