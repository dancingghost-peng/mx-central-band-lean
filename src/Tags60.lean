import Path60
import Count59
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

namespace Scene
variable (s : Scene) {b : Tuple}
def pairs := (((both s.R).erase 0) ×ˢ (s.S ×ˢ s.S)).filter fun x =>
  x.1 ∣ (x.2.1:ℤ)-x.2.2

theorem pair_count {t : ℕ} (ht : 2 ≤ t)
    (hd : ∀ x ∈ s.S, ∀ y ∈ s.S, x ≠ y → ((x-y)+(y-x)).divisors.card ≤ t) :
    s.pairs.card ≤ s.S.card^2*(t*t)+s.S.card*(s.R*t) := by
  apply le_trans _ (count_lanes s.S s.R t hd)
  apply card_le_card_of_injOn (fun x => (x.2,x.1.natAbs,if x.1<0 then 1 else 0))
  · rintro ⟨r,j,l⟩ h
    obtain ⟨hp,hr⟩ := mem_filter.mp h
    obtain ⟨ha,hb⟩ := mem_product.mp hp
    obtain ⟨hn,hu⟩ := mem_both.mp ha
    have hd : r.natAbs ∣ (j-l)+(l-j) := by
      rw [show j-l+(l-j) = ((j:ℤ)-l).natAbs by omega]
      exact Int.natAbs_dvd_natAbs.mpr hr
    have hh : (if r<0 then 1 else 0) ∈ range t := by rw [mem_range];split <;> omega
    by_cases e : j=l
    · subst l
      exact mem_union_right _ (mem_biUnion.mpr ⟨j,(mem_product.mp hb).1,
        mem_product.mpr ⟨mem_singleton_self _,mem_product.mpr ⟨mem_Icc.mpr ⟨hn,hu⟩,hh⟩⟩⟩)
    · apply mem_union_left
      refine mem_biUnion.mpr ⟨(j,l),hb,mem_product.mpr ⟨mem_singleton_self _,
        mem_product.mpr ⟨?_,hh⟩⟩⟩
      rw [if_neg e]
      exact Nat.mem_divisors.mpr ⟨hd,by dsimp only;omega⟩
  · rintro ⟨r,j,l⟩ _ ⟨r',j',l'⟩ _ h
    simp only [Prod.mk.injEq] at h ⊢
    obtain ⟨⟨rfl,rfl⟩,hh,h⟩ := h
    split at h <;> split at h <;> omega

theorem paths_count : s.paths.card ≤ s.pairs.card*s.side.card^2 := by
  rw [sq,←card_product,←card_product]
  apply card_le_card_of_injOn (fun b => ((b.r,b.j,b.l),(b.c,b.d,b.u),(b.e,b.f,b.v)))
  · intro b h
    have a := s.valid h
    obtain ⟨m,n,_,_,he⟩ := a.sol
    have hm : b.r ∣ (b.j:ℤ)-b.l := ⟨n-m,by linear_combination he⟩
    have hs (c d u : ℕ) (hc : c ∈ s.C) (hd : d ∣ c) (hu : u ∣ s.X) :
        (c,d,u) ∈ s.side :=
      mem_biUnion.mpr ⟨c,hc,mem_image.mpr ⟨(d,u),mem_product.mpr
        ⟨Nat.mem_divisors.mpr ⟨hd,(s.aux _ hc).1.ne_zero⟩,
          Nat.mem_divisors.mpr ⟨hu,s.xp.ne'⟩⟩,rfl⟩⟩
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨mem_both.mpr
      ⟨Int.natAbs_pos.mpr a.hn,a.size⟩,mem_product.mpr ⟨a.hj,a.hl⟩⟩,hm⟩,
      mem_product.mpr ⟨hs _ _ _ a.hc a.hd a.hu,hs _ _ _ a.he a.hf a.hv⟩⟩
  · rintro ⟨_,_,_,_,_,_,_,_,_⟩ _ ⟨_,_,_,_,_,_,_,_,_⟩ _ h
    simp only [Prod.mk.injEq] at h
    grind
end Scene

end MX60
