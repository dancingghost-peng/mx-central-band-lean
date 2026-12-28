import Seven55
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

variable {q : ℕ} {e : Ax}
def active55 (H t : ℕ) (e : Ax) :=
  (tile H e).filter (fun x => Labels.lower H < x.prod ∧ x.prod ≤ t)

theorem raw_tile (H X t q : ℕ) (e : Ax) :
    tileSum H X t q e = ∑ x ∈ active55 H t e, residue X q x.prod := by
  have h (x : Four) (hx : x ∈ active55 H t e) : x.prod-1 ∈ range t := by
    have := (mem_filter.mp hx).2
    exact mem_range.mpr (by omega)
  rw [←sum_fiberwise_of_maps_to (g:=fun x : Four => x.prod-1) h]
  apply sum_congr rfl
  intro j hj
  have he : (active55 H t e).filter (fun x => x.prod-1=j) =
      if Labels.lower H < j+1 then slice55 H (j+1) e else ∅ := by
    rw [slice_eq]
    have := mem_range.mp hj
    ext x
    split <;> simp only [active55,mem_filter,notMem_empty] <;> grind
  have hs (x : Four) (hx : x ∈ (active55 H t e).filter (fun x => x.prod-1=j)) :
      residue X q x.prod = residue X q (j+1) := by
    obtain ⟨ha,hb⟩ := mem_filter.mp hx
    have := (mem_filter.mp ha).2.1
    rw [show x.prod=j+1 by omega]
  rw [sum_congr rfl hs,he,row55]
  split <;> simp [nsmul_eq_mul]

def term (X n : ℕ) (χ : Ch q) := (starRingEnd ℂ) (χ X)*χ n
theorem orth (hq : 0 < q) (hX : X.Coprime q) (n : ℕ) :
    (residue X q n:ℂ) = (∑ χ ∈ (univ : Finset (Ch q)).erase 1, term X n χ)/(q.totient:ℂ) := by
  have : NeZero q := ⟨hq.ne'⟩
  have hc : (q.totient:ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hq).ne'
  by_cases hn : n.Coprime q
  · have hu (z : ℕ) (hz : z.Coprime q) : z%q ∈ units q :=
      mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hq),(cpp ..).mpr hz⟩
    have he := unit_orth (hu X hX) (hu n hn)
    simp only [ZMod.natCast_mod] at he
    rw [←sum_erase_add _ _ (mem_univ (1 : Ch q)),
      MulChar.one_apply ((ZMod.isUnit_iff_coprime ..).mpr hX),
      MulChar.one_apply ((ZMod.isUnit_iff_coprime ..).mpr hn),map_one,mul_one] at he
    unfold term residue
    rw [eq_sub_of_add_eq he,if_pos hn]
    by_cases h : n%q = X%q
    · rw [if_pos h,if_pos h.symm];push_cast;field_simp
    rw [if_neg h,if_neg (Ne.symm h)];push_cast;ring
  have hm : n%q ≠ X%q := by
    intro e
    apply hn
    rw [← cpp,e,cpp]
    exact hX
  have hz (χ : Ch q) : term X n χ = 0 := by
    rw [term,χ.map_nonunit (mt (ZMod.isUnit_iff_coprime ..).mp hn),mul_zero]
  simp [residue,hm,hn,hz]

def signal (H t X : ℕ) (e : Ax) (χ : Ch q) :=
  (starRingEnd ℂ) (χ X) * ∑ x ∈ active55 H t e, χ x.prod

theorem mode_split (hq : 0 < q) (hX : X.Coprime q) :
    (tileSum H X t q e:ℂ) =
      (∑ χ ∈ (univ : Finset (Ch q)).erase 1, signal H t X e χ)/(q.totient:ℂ) := by
  rw [raw_tile,Complex.ofReal_sum]
  simp only [orth hq hX,signal,term,mul_sum,←sum_div]
  rw [sum_comm]

end MX55
