import Gaps81
open Finset Filter
noncomputable section
namespace MX81
open MX Real MX79
open MX80
open scoped FourierTransform ComplexConjugate
open MX53 (tau tn)
open MX76 (Env slack76 environs)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
variable {H X M N m n p q r g t a b k s w v l u i j d : ℕ}
variable {P Q S : Finset ℕ} {G A B U : ℝ} {c f : ℕ → ℝ}
variable {x y x' y' : Trip} {z z' : Trip × Trip} {D : Finset (Trip × Trip)}

def forget (z : Duo) := ((z.1.1,z.1.2.1),z.2)

theorem one_slice {j : ℕ} (hm : 0<m) (hm' : m ∣ X^j)
    (hd : ∀ z ∈ D, Pair X N b q d S U z)
    (hh : ∀ z ∈ D, (m:ℤ) ∣ delta81 q d z.1 z.2)
    (hu : 0≤U) (p r : ℕ) (y : Trip) :
    ((D.filter (fun z => forget z = ((p,r),y))).card:ℝ) ≤
      1+2*U*(m.gcd (diff p r):ℝ)/m := by
  let E := D.filter fun z => forget z = ((p,r),y)
  have he (z) (hz : z ∈ E) : z.1.1=p ∧ z.1.2.1=r ∧ z.2=y := by
    have ht := (mem_filter.mp hz).2
    simp only [forget,Prod.mk.injEq] at ht
    exact ⟨ht.1.1,ht.1.2,ht.2⟩
  have hf : Set.InjOn (fun z : Duo => z.1.2.2) E := by
    intro z hz w hw hi
    obtain ⟨ha,hb,hc⟩ := he z hz
    obtain ⟨ha',hb',hc'⟩ := he w hw
    exact Prod.ext (Prod.ext (ha.trans ha'.symm) (Prod.ext (hb.trans hb'.symm) hi))
      (hc.trans hc'.symm)
  rw [←(step_price hm U p r).2]
  refine separate hu (step_price hm U p r).1
    (fun z hz => (hd z (mem_filter.mp hz).1).l.bd) hf ?_
  intro z hz w hw
  obtain ⟨ha,hb,hc⟩ := he z hz
  obtain ⟨ha',hb',hc'⟩ := he w hw
  have ht := (mem_filter.mp hz).1
  have ht' := (mem_filter.mp hw).1
  rw [←ha,←hb]
  exact shift_b hm hm' (hd z ht) (hd w ht') (ha.trans ha'.symm)
    (hb.trans hb'.symm) (hc.trans hc'.symm) (hh z ht) (hh w ht')

theorem in_range (hb : b≤2*N) (h : Row X N b q d S U x) :
    (x.1,x.2.1) ∈ goodPairs N := by
  have ha := (mem_Icc.mp (mem_filter.mp (band_ok h.rb.a)).1).2
  have hc := (mem_Icc.mp (mem_filter.mp (band_ok h.rb.b')).1).2
  exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨h.red.pos,ha.trans hb⟩,
    mem_Icc.mpr ⟨h.blue.pos,hc.trans hb⟩⟩,h.ne⟩

theorem count_support (hb : b≤2*N) (hu : 0≤U) (X q d : ℕ) (S : Finset ℕ) :
    ((support X N b q d S U).card:ℝ) ≤ 8*(N:ℝ)^2*U := by
  have hi : support X N b q d S U ⊆ hits N ×ˢ hits N ×ˢ liveHz U := by
    intro x hx
    obtain ⟨ha,hb'⟩ := mem_product.mp (mem_filter.mp (in_range hb (row_iff.mp hx))).1
    exact mem_product.mpr ⟨ha,mem_product.mpr ⟨hb',(mem_live ..).mpr
      ⟨(row_iff.mp hx).nz,(row_iff.mp hx).bd⟩⟩⟩
  apply (Nat.cast_le.mpr (card_le_card hi)).trans
  rw [card_product,card_product,hits_card]
  push_cast
  apply le_trans (b:=2*(N:ℝ)*(2*N*(2*U)))
  · gcongr;exact freq_card hu
  exact le_of_eq (by ring)

theorem count_twins (hb : b≤2*N) (hu : 0≤U) (hd : ∀ z ∈ D, Pair X N b q d S U z)
    (ht : ∀ z ∈ D, twin z) :
    (D.card:ℝ) ≤ 16*(N:ℝ)^2*U^2 := by
  have hi : D.card ≤ (support X N b q d S U ×ˢ liveHz U).card := by
    apply card_le_card_of_injOn (fun z : Duo => (z.1,z.2.2.2))
    · intro z hz
      exact mem_product.mpr ⟨row_iff.mpr (hd z hz).l,
        (mem_live ..).mpr ⟨(hd z hz).r.nz,(hd z hz).r.bd⟩⟩
    intro z hz w hw he
    simp only [Prod.mk.injEq] at he
    refine Prod.ext he.1 (Prod.ext ?_ (Prod.ext ?_ he.2))
    · rw [←(ht z hz).1,←(ht w hw).1,he.1]
    rw [←(ht z hz).2,←(ht w hw).2,he.1]
  apply (Nat.cast_le.mpr hi).trans
  rw [card_product,Nat.cast_mul]
  exact (mul_le_mul (count_support hb hu X q d S) (freq_card hu)
    (by positivity) (by positivity)).trans_eq (by ring)

end MX81

