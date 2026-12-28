import End50
open Finset Filter
noncomputable section
namespace MX51
open MX MX18 MX19 MX19.Estimate MX48 MX49
open scoped FourierTransform ContDiff Classical
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 18000
open Real MX19.Estimate.Spec MX50
variable {H i X d R U j v : ℕ} {r : ℤ} {e : ℤ × ℕ}


theorem twoH (f : Frame H i d) : 2*H ≤ H^8 := by
  have hb := f.big
  have h : 2 ≤ H^7 := (show 2 ≤ 4^7 by decide).trans (Nat.pow_le_pow_left hb _)
  exact (Nat.mul_le_mul_right _ h).trans (by ring_nf;exact le_rfl)

theorem shared_count (f : Frame H i d) (hs : Divs H)
    (hj : Axes H i X j) (S : Finset ℕ) (ha : ∀ v ∈ S, Axes H i X v) :
    ((S.filter (fun v => ¬ j.Coprime v)).card:ℝ) ≤ T H*(2*J H i/MX48.cut H) := by
  have hp := f.h
  have hcut : 0 < MX48.cut H := by
    have : 0 < (H:ℝ) := by linarith
    unfold MX48.cut; positivity
  let A := S.filter (fun v => ¬ j.Coprime v)
  have hu : j ≤ H^8 := hj.span.2.2.le.trans ((Nat.mul_le_mul_left _ (Jle f)).trans (twoH f))
  have hh : (j.divisors.card:ℝ) ≤ T H := hs _ hu
  rw [←mul_div_assoc,le_div_iff₀ hcut]
  have hb (v : ℕ) (hv : v ∈ A) : MX48.cut H ≤
      ∑ p ∈ j.divisors, if p ∣ v then (p:ℝ) else 0 := by
    obtain ⟨p,hp,hj',hv'⟩ := Nat.Prime.not_coprime_iff_dvd.mp (mem_filter.mp hv).2
    have hjp := hj.big
    have h := hj.rough p (Nat.mem_primeFactors.mpr ⟨hp,hj',by omega⟩)
    apply h.le.trans
    have hm : p ∈ j.divisors := Nat.mem_divisors.mpr ⟨hj',by omega⟩
    simpa only [if_pos hv'] using single_le_sum
      (f:=fun t => if t ∣ v then (t:ℝ) else 0)
      (fun t _ => by split <;> positivity) hm
  have hm : ∀ v ∈ A, 0 < v ∧ v ≤ 2*J H i :=
    fun v hv => ⟨lt_trans Nat.zero_lt_one (ha v (mem_filter.mp hv).1).big,
      (ha v (mem_filter.mp hv).1).span.2.2.le⟩
  have h := sum_le_sum hb
  rw [sum_const,nsmul_eq_mul,sum_comm] at h
  apply h.trans
  apply (sum_le_sum fun p _ => multiples A hm p).trans
  rw [sum_const,nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat]
  exact mul_le_mul_of_nonneg_right hh (by positivity)

theorem r_shared (f : Frame H i d) (hs : Divs H) (hj : Axes H i X j)
    (hv : Axes H i X v) (he : j ≠ v) (S : Finset ℤ) :
    ((S.filter (fun r => r ∣ (j:ℤ)-v)).card:ℝ) ≤ 2*T H := by
  let n := ((j:ℤ)-v).natAbs
  have hn : n ≠ 0 := by unfold n; omega
  have hh := (Nat.mul_le_mul_left 2 (Jle f)).trans (twoH f)
  have hu : n ≤ H^8 := by
    have := hj.span.2.2.le.trans hh
    have := hv.span.2.2.le.trans hh
    unfold n
    omega
  let A := n.divisors.image (fun m : ℕ => (m:ℤ))
  have hb : S.filter (fun r => r ∣ (j:ℤ)-v) ⊆ A ∪ A.image Neg.neg := by
    intro r hr
    have hd := (mem_filter.mp hr).2
    have hh : r.natAbs ∈ n.divisors := Nat.mem_divisors.mpr ⟨Int.natAbs_dvd_natAbs.mpr hd,hn⟩
    have hm : (r.natAbs:ℤ) ∈ A := mem_image_of_mem (fun m : ℕ => (m:ℤ)) hh
    apply mem_union.mpr
    rcases le_total 0 r with h|h
    · exact Or.inl (by simpa [Int.natCast_natAbs,abs_of_nonneg h] using hm)
    · exact Or.inr (mem_image.mpr ⟨_,hm,by omega⟩)
  have hc : A.card ≤ n.divisors.card := card_image_le
  have ht := (card_le_card hb).trans ((card_union_le _ _).trans
    (Nat.add_le_add hc (card_image_le.trans hc)))
  apply (Nat.cast_le.mpr ht).trans
  rw [Nat.cast_add,two_mul]
  exact add_le_add (hs n hu) (hs n hu)

end MX51
