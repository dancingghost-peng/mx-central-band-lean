import Local55
import Residue55
open Finset Filter
noncomputable section
namespace MX55
open MX MX19 MX19.Estimate MX48 MX49 MX50 MX53 MX54
open scoped FourierTransform ContDiff Classical
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000
open Real
variable {H W X i d t n : ℕ} {hw : 0 < W} {Q : Finset ℕ} {b : ℝ}

open DirichletCharacter
variable {e : Ax} {q : ℕ}
def barrier (H : ℕ) := ⌊(logScale H)^100⌋₊
def lowSet (H q : ℕ) :=
  ((univ : Finset (Ch q)).erase 1).filter (fun χ => χ.conductor ≤ barrier H)

theorem small_number (hq : 0 < q) (H : ℕ) : ((lowSet H q).card:ℝ) ≤ (logScale H)^200 := by
  have : NeZero q := ⟨hq.ne'⟩
  have hm (χ : Ch q) (h : χ ∈ lowSet H q) : χ.conductor ∈ Icc 1 (barrier H) :=
    mem_Icc.mpr ⟨Nat.pos_of_ne_zero χ.conductor_ne_zero,(mem_filter.mp h).2⟩
  have he (d : ℕ) (hd : d ∈ Icc 1 (barrier H)) :
      ((lowSet H q).filter fun χ => χ.conductor=d).card ≤ barrier H := by
    obtain ⟨hd₁,hd₂⟩ := mem_Icc.mp hd
    have : NeZero d := ⟨by omega⟩
    by_cases hdq : d ∣ q
    · have hs : ((lowSet H q).filter fun χ => χ.conductor=d) ⊆
          (univ : Finset (Ch d)).image (changeLevel hdq) := by
        intro χ h
        have eq := (mem_filter.mp h).2
        subst d
        exact mem_image.mpr ⟨_,mem_univ _,χ.changeLevel_primitiveCharacter⟩
      apply ((card_le_card hs).trans card_image_le).trans
      rw [card_univ,← Nat.card_eq_fintype_card,
        DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
      exact (Nat.totient_le d).trans hd₂
    have hh : ((lowSet H q).filter fun χ => χ.conductor=d) = ∅ := by
      apply filter_eq_empty_iff.mpr
      intro χ _ he
      exact hdq (he ▸ χ.conductor_dvd_level)
    rw [hh,card_empty]
    exact Nat.zero_le _
  have h := sum_fiberwise_of_maps_to hm (fun _ => (1:ℕ))
  simp only [sum_const,smul_eq_mul,mul_one] at h
  have hc : (lowSet H q).card ≤ barrier H ^ 2 := by
    rw [←h]
    apply (sum_le_sum he).trans
    simp [Nat.card_Icc,sq]
  apply (Nat.cast_le.mpr hc).trans
  rw [Nat.cast_pow,show (200:ℕ)=100*2 by decide,pow_mul]
  exact pow_le_pow_left₀ (by positivity) (Nat.floor_le (by positivity)) 2

theorem descent (χ : Ch q) (H t : ℕ) (e : Ax) :
    ∑ x ∈ active55 H t e, χ (x.prod:ZMod q) =
      ∑ x ∈ live55 H t q e, χ.primitiveCharacter (x.prod:ZMod χ.conductor) := by
  have hs : live55 H t q e = (active55 H t e).filter (fun x : Four => x.prod.Coprime q) := by
    ext x; simp [live55,active55,and_assoc]
  rw [hs,sum_filter]
  apply sum_congr rfl
  intro x _
  split
  · rename_i h
    have hu := (ZMod.isUnit_iff_coprime ..).mpr h
    calc
      _ = (changeLevel χ.conductor_dvd_level χ.primitiveCharacter) (x.prod:ZMod q) :=
        by rw [χ.changeLevel_primitiveCharacter]
      _ = _ := by
        rw [←hu.unit_spec,changeLevel_eq_cast_of_dvd,hu.unit_spec,ZMod.cast_natCast χ.conductor_dvd_level]
  exact χ.map_nonunit (mt (ZMod.isUnit_iff_coprime ..).mp (by assumption))

theorem small_signal (sw : PrimeSW H) (a : Room H) (ht : t ≤ H)
    (hq : 0 < q) (hu : q ≤ H) (χ : Ch q) (hχ : χ ∈ lowSet H q) :
    ‖signal H t X e χ‖ ≤ size H 396 := by
  have : NeZero q := ⟨hq.ne'⟩
  have hp := χ.conductor_ne_zero
  obtain ⟨h₁,h₂⟩ := mem_filter.mp hχ
  have hn := mt χ.eq_one_iff_conductor_eq_one.mpr (mem_erase.mp h₁).1
  have hl := a.pos
  have hb : (χ.conductor:ℝ) ≤ (logScale H)^400 :=
    (Nat.cast_le.mpr h₂).trans ((Nat.floor_le (by positivity : 0 ≤ (logScale H)^100)).trans
      (pow_le_pow_right₀ a.oneL (by decide)))
  rw [signal,descent,norm_mul,Complex.norm_conj]
  apply (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)).trans
  exact local55 sw a ht hq hu (by omega) hb (mem_filter.mpr
    ⟨mem_univ _,χ.primitiveCharacter_isPrimitive⟩)

end MX55
