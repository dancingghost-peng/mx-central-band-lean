import Full48
open Finset
noncomputable section
namespace MX48
open MX MX19
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

variable {H W n : ℕ}
theorem reaches {x : Four} (hx : x ∈ full H n) (h : n ≤ H) :
    key x ∈ exponents H := by
  have he := (mem_full.mp hx).1
  have hs := (mem_full.mp hx).2
  have hu := hs.1.1
  have hj := hs.2.1.1
  have hk := hs.2.2.1.1
  have hv := hs.2.2.2.1
  have hp : 0 < n := by rw [← he,Four.prod]; positivity
  apply Fintype.mem_piFinset.mpr
  intro i
  apply mem_range.mpr
  apply Nat.lt_succ_of_le
  apply Nat.log_mono_right
  apply le_trans _ h
  apply Nat.le_of_dvd hp
  rw [← he,prod_vec]
  exact dvd_prod_of_mem (vec x) (mem_univ i)
theorem complete {x : Four} (hw : 0 < W) (hx : x ∈ full H n)
    (hl : Labels.lower H < n) (ht : n ≤ H/2) :
    x ∈ (table H hw).rows ↔ ∃ π, useful H (key x) π := by
  constructor
  · intro hm
    obtain ⟨i,hi,hi'⟩ := mem_biUnion.mp hm
    rw [original_key hi']
    exact ⟨_,witness hi⟩
  · intro h
    let i := Encodable.encode (key x)
    have hkey : key x = uncode i := (decode _).symm
    have hi : i ∈ indices H := mem_image.mpr
      ⟨_,mem_filter.mpr ⟨reaches hx (by omega),h⟩,rfl⟩
    apply mem_biUnion.mpr
    refine ⟨i,hi,member.mpr ⟨undo (σ H i).symm x,?_,?_,?_,invert _ _⟩⟩
    · obtain ⟨_,a,b,c,d⟩ := mem_full.mp hx
      have hr (j : Fin 4) : Rough (cut H) (vec x j) := by
        fin_cases j
        · exact a
        · exact b
        · exact c
        · exact d
      have on (j : Fin 4) : vec x ((σ H i).symm j) ∈
          roughAxis H (2^(dims H i j)) (2*2^(dims H i j)) := by
        simp only [dims,oriented,Function.comp_apply,← hkey,key]
        have hu := hr ((σ H i).symm j)
        have hv := hu.1
        apply mem_filter.mpr
        refine ⟨mem_Ico.mpr ⟨Nat.pow_log_le_self 2 (Nat.ne_of_gt (lt_trans Nat.zero_lt_one hv)),?_⟩,hu⟩
        rw [← pow_succ']
        exact Nat.lt_pow_succ_log_self (by decide : 1 < 2) _
      exact tile_mem.mpr ⟨⟨on 0,on 3⟩,on 2,on 1⟩
    · rwa [preserve,(mem_full.mp hx).1]
    · rwa [preserve,(mem_full.mp hx).1]
end MX48
