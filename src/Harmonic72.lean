import Gap72
open Finset Filter
noncomputable section
namespace MX72
open MX MX19 MX19.Estimate MX19.Estimate.Spec
open MX48 (moduli bands band oriented Perm undo preserve invert tile low cut rough)
open MX55 (active55 tileSum highTile activeTags size routeB routeT routeW sorted55 perm55)
open MX71 (fits hasSingle)
open scoped FourierTransform Classical
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
variable {H d X q n k j c t : ℕ} {e : MX48.Ax} {x : Four}

open MX53 (Room)
open Real

def roughs (H : ℕ) := (Icc 1 H).filter (rough (cut H))

theorem rough_div {a b : ℕ} (h : rough (cut H) b) (hd : a ∣ b) (hb : 0 < b) :
    rough (cut H) a := by
  intro p hp
  obtain ⟨hr,hh,_⟩ := Nat.mem_primeFactors.mp hp
  exact h p (Nat.mem_primeFactors.mpr ⟨hr,hh.trans hd,hb.ne'⟩)

theorem common (a : Room H) (hn : 0 < n) (hu : n ≤ H) :
    (((roughs H).filter (fun d => d ∣ n)).card:ℝ) ≤ MX53.B := by
  let S := (roughs H).filter (fun d => d ∣ n)
  have hl : S.lcm id ∣ n := Finset.lcm_dvd (fun d hd => (mem_filter.mp hd).2)
  have hp := Nat.pos_of_dvd_of_pos hl hn
  have hr : rough (cut H) (S.lcm id) := by
    intro p h
    obtain ⟨hpp,hd,_⟩ := Nat.mem_primeFactors.mp h
    obtain ⟨d,hm,hv⟩ := (hpp.prime.dvd_finsetProd_iff id).mp (hd.trans (Finset.lcm_dvd_prod S id))
    obtain ⟨ht,_⟩ := mem_filter.mp hm
    obtain ⟨he,hf⟩ := mem_filter.mp ht
    exact hf p (Nat.mem_primeFactors.mpr ⟨hpp,hv,(show 0 < d from (mem_Icc.mp he).1).ne'⟩)
  have hsub : S ⊆ (S.lcm id).divisors :=
    fun _ h => Nat.mem_divisors.mpr ⟨Finset.dvd_lcm h,hp.ne'⟩
  have h3 := (Nat.le_of_dvd hn hl).trans (hu.trans (Nat.le_self_pow (by decide : 3 ≠ 0) H))
  exact (Nat.cast_le.mpr (card_le_card hsub)).trans
    (MX53.few (by exact_mod_cast (show 1 < H from a.big)) hp h3 hr)

theorem multi (a : Room H) :
    (∑ d ∈ roughs H, (↑(H/d):ℝ)) ≤ H*MX53.B := by
  calc
    _ = ∑ d ∈ roughs H, ∑ j ∈ range H, if d ∣ j+1 then (1:ℝ) else 0 := by
      simp only [←sum_filter,sum_const,nsmul_eq_mul,mul_one,Nat.card_multiples]
    _ = ∑ j ∈ range H, (((roughs H).filter (fun d => d ∣ j+1)).card:ℝ) := by
      rw [sum_comm]
      simp only [←sum_filter,sum_const,nsmul_eq_mul,mul_one]
    _ ≤ ∑ _j ∈ range H, MX53.B :=
      sum_le_sum fun _ h => common a (Nat.succ_pos _) (mem_range.mp h)
    _ = _ := by simp

theorem harmonic (a : Room H) :
    (∑ d ∈ roughs H, (1:ℝ)/d) ≤ 2*MX53.B := by
  have hh : (0:ℝ) < H := by exact_mod_cast (show 0 < H by have := a.big;omega)
  apply (mul_le_mul_iff_right₀ hh).mp
  rw [mul_sum]
  calc
    _ ≤ ∑ d ∈ roughs H, 2*(↑(H/d):ℝ) := by
      apply sum_le_sum
      intro d hd
      obtain ⟨hd,hu⟩ := mem_Icc.mp (mem_filter.mp hd).1
      have hk : H/d ≠ 0 := (Nat.div_pos hu hd).ne'
      have hf : H < (H/d+1)*d := (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self _)
      rw [← mul_div_assoc,mul_one,div_le_iff₀ (by positivity)]
      exact_mod_cast hf.le.trans (Nat.mul_le_mul_right d (show H/d+1 ≤ 2*(H/d) by omega))
    _ ≤ H*(2*MX53.B) := by rw [←mul_sum];linarith [multi a]
end MX72
