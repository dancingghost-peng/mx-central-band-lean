import Euler72
open Finset Filter
noncomputable section
namespace MX73
open MX MX19 MX19.Estimate 
open MX48 (moduli bands band oriented Perm undo preserve invert tile low cut rough)
open MX55 (active55 tileSum highTile activeTags size routeB routeT routeW sorted55 perm55)
open MX71 (fits hasSingle)
open scoped FourierTransform Classical
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
variable {H d X q n k j c t : ℕ} {e : MX48.Ax} {x : Four}

open MX72 (keep D centralTags pack okP err)
open MX53 (Room tau tn)
open Real
variable {P V Q : Finset ℕ} {v w : ℕ} {B : ℝ}

abbrev Mark := ℕ × Finset ℕ
def wt (a : Mark) := pack a.1 a.2
def test (P : Finset ℕ) (k : ℕ) := P.powerset.filter (fun S => S.card ≤ 2*k)
def readset (V P : Finset ℕ) (k : ℕ) := V ×ˢ test P k
def mods (V P : Finset ℕ) (k : ℕ) := (readset V P k).image wt

theorem test_mem {S : Finset ℕ} : S ∈ test P k ↔ S ⊆ P ∧ S.card ≤ 2*k := by
  simp only [test,mem_filter,mem_powerset]
theorem repr (hw : w ∈ mods V P k) :
    ∃ v ∈ V, ∃ S ⊆ P, S.card ≤ 2*k ∧ pack v S = w := by
  obtain ⟨⟨v,S⟩,hm,h⟩ := mem_image.mp hw
  obtain ⟨hv,hs⟩ := mem_product.mp hm
  exact ⟨v,hv,S,(test_mem.mp hs).1,(test_mem.mp hs).2,h⟩

theorem unpack (P V : Finset ℕ) (k : ℕ) (f : ℕ → ℝ) :
    (∑ v ∈ V, ∑ j ∈ range (2*k+1), ∑ S ∈ P.powersetCard j, f (pack v S)) =
    ∑ a ∈ readset V P k, f (wt a) := by
  rw [readset,sum_product]
  apply sum_congr rfl
  intro v _
  have h : ∀ S ∈ test P k, S.card ∈ range (2*k+1) :=
    fun S hs => mem_range.mpr (Nat.lt_succ_of_le (test_mem.mp hs).2)
  rw [←sum_fiberwise_of_maps_to h]
  apply sum_congr rfl
  intro j hj
  have he : (test P k).filter (fun S => S.card=j) = P.powersetCard j := by
    ext S
    rw [mem_filter,test_mem,mem_powersetCard]
    have := mem_range.mp hj
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,by omega⟩,h.2⟩⟩
  rw [he];rfl

theorem detect (hp : ∀ p ∈ P, Nat.Prime p) {S : Finset ℕ} (hs : S ⊆ P) {p : ℕ}
    (h : p.Prime) : p ∣ (∏ i ∈ S, i) ↔ p ∈ S := by
  refine ⟨fun hd => ?_,fun hh => dvd_prod_of_mem (fun i : ℕ => i) hh⟩
  obtain ⟨i,hi,hp'⟩ := (h.prime.dvd_finsetProd_iff _).mp hd
  rwa [(Nat.prime_dvd_prime_iff_eq h (hp i (hs hi))).mp hp']

theorem positive (hv : ∀ v ∈ V, 0 < v) (hp : ∀ p ∈ P, Nat.Prime p)
    (hw : w ∈ mods V P k) : 0 < w := by
  obtain ⟨v,hv',S,hs,_,rfl⟩ := repr hw
  exact Nat.mul_pos (hv v hv') (prod_pos (fun p h => (hp p (hs h)).pos))

theorem readings (hv : ∀ v ∈ V, 0 < v) (hp : ∀ p ∈ P, Nat.Prime p)
    (hw : w ∈ mods V P k) :
    ((readset V P k).filter (fun a => wt a = w)).card ≤ w.divisors.card := by
  apply card_le_card_of_injOn Prod.fst
  · intro a ha
    exact Nat.mem_divisors.mpr ⟨⟨∏ i ∈ a.2, i,(mem_filter.mp ha).2.symm⟩,(positive hv hp hw).ne'⟩
  rintro ⟨v,S⟩ ha ⟨u,T⟩ hb he
  change v=u at he
  subst u
  obtain ⟨ma,wa⟩ := mem_filter.mp ha
  obtain ⟨mb,wb⟩ := mem_filter.mp hb
  obtain ⟨h,mS⟩ := mem_product.mp ma
  have hS := (test_mem.mp mS).1
  have hT := (test_mem.mp (mem_product.mp mb).2).1
  have eq : (∏ i ∈ S, i) = ∏ i ∈ T, i := Nat.eq_of_mul_eq_mul_left (hv v h) (wa.trans wb.symm)
  have he : S=T := by
    ext p
    by_cases hh : p ∈ P
    · rw [← detect hp hS (hp p hh),← detect hp hT (hp p hh),eq]
    exact iff_of_false (fun g => hh (hS g)) (fun g => hh (hT g))
  rw [he]

theorem merged (hv : ∀ v ∈ V, 0 < v) (hp : ∀ p ∈ P, Nat.Prime p)
    (k : ℕ) (f : ℕ → ℝ) (hn : ∀ w, 0 ≤ f w) :
    (∑ v ∈ V, ∑ j ∈ range (2*k+1), ∑ S ∈ P.powersetCard j, f (pack v S)) ≤
      ∑ w ∈ mods V P k, tau w * f w := by
  rw [unpack,←sum_fiberwise_of_maps_to (s:=readset V P k) (g:=wt) (t:=mods V P k)
    (fun x hx => mem_image_of_mem _ hx)]
  apply sum_le_sum
  intro w hw
  apply le_trans (b:=∑ _a ∈ (readset V P k).filter (fun a => wt a = w), f w)
  · exact le_of_eq (sum_congr rfl fun a h => congrArg f (mem_filter.mp h).2)
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (readings hv hp hw)) (hn w)
end MX73
