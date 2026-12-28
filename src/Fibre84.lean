import Count84

open Finset Filter
noncomputable section
namespace MX84
open MX Real MX83
open MX19
open MX48 (Ax moduli bands band Qs low tile oriented Perm cut rough)
open MX77 (m0 breadth)
open MX55 (size)
open scoped FourierTransform ComplexConjugate Classical
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 20000
variable {H X M N m n p q r g t a b k s w v l u i j d W : ℕ}
variable {P Q S : Finset ℕ} {G A B U : ℝ}
variable {e : Ax} {y x : Four} {δ : Bool} {hw : 0<W} {κ : Key}

def kept (C : Finset Four) (v : ℕ) := (C.image inn).filter fun z => (times z).Coprime v
def column (A : Finset Two) (n : ℕ) := (A.filter fun z => z.1=n).image Prod.snd
theorem column_iff {A : Finset Two} : p ∈ column A n ↔ (n,p) ∈ A := by
  simp [column]

theorem facts (hy : Setup H t B e y)
    (hp : p ∈ column (kept (cell H X e δ l hw κ) v) n) :
    p.Prime ∧ cut H < (p:ℝ) ∧ p.Coprime (X*v) ∧ p < 2*jBase e ∧
      digit W (jBase e) p = κ.2.1.2 := by
  obtain ⟨he,hv⟩ := mem_filter.mp (column_iff.mp hp)
  obtain ⟨_,hj,hx⟩ := live he
  have ha := hy.prime _ hj
  have hb := mem_filter.mp hj
  refine ⟨ha,hb.2.2 _ (by rw [ha.primeFactors];exact mem_singleton_self _),
    Nat.coprime_mul_iff_right.mpr ⟨(Nat.coprime_mul_iff_left.mp hx).2,
      (Nat.coprime_mul_iff_left.mp hv).2⟩,(mem_Ico.mp hb.1).2,?_⟩
  obtain ⟨x,hx,h⟩ := mem_image.mp he
  have : x.j=p := congrArg Prod.snd h
  rw [←this]
  exact (cell_iff.mp hx).2.2.2.1

theorem convex84 (hy : Setup H t B e y)
    (hp : p ∈ column (kept (cell H X e δ l hw κ) v) n)
    (hu : u ∈ column (kept (cell H X e δ l hw κ) v) n)
    (hl : p ≤ r) (hr : r ≤ u) (h : r.Prime) (hc : r.Coprime (X*v)) :
    r ∈ column (kept (cell H X e δ l hw κ) v) n := by
  obtain ⟨he,hv⟩ := mem_filter.mp (column_iff.mp hp)
  have hf := facts hy hp
  have hg := facts hy hu
  have hj : r ∈ jAxis H e := by
    refine mem_filter.mpr ⟨mem_Ico.mpr ⟨(mem_Ico.mp (mem_filter.mp (live he).2.1).1).1.trans hl,
      hr.trans_lt hg.2.2.2.1⟩,h.one_lt,?_⟩
    rw [h.primeFactors]
    intro s hs
    rw [mem_singleton.mp hs]
    exact hf.2.1.trans_le (Nat.cast_le.mpr hl)
  have hd : digit W (jBase e) r = κ.2.1.2 :=
    le_antisymm ((MX54.mono_digit hr).trans_eq hg.2.2.2.2)
      (hf.2.2.2.2.symm.trans_le (MX54.mono_digit hl))
  obtain ⟨hX,hv'⟩ := Nat.coprime_mul_iff_right.mp hc
  apply column_iff.mpr
  refine mem_filter.mpr ⟨?_,Nat.coprime_mul_iff_left.mpr ⟨(Nat.coprime_mul_iff_left.mp hv).1,hv'⟩⟩
  obtain ⟨x,hx,hx'⟩ := mem_image.mp he
  obtain ⟨ha,hb,hh,_,hk,hs⟩ := cell_iff.mp hx
  obtain ⟨hm,_,hn,ht,hb',_,hk'⟩ := supp_iff.mp ha
  have hh' : x.k=n := congrArg Prod.fst hx'
  exact mem_image.mpr ⟨⟨x.u,r,x.k,x.v⟩,cell_iff.mpr
    ⟨supp_iff.mpr ⟨hm,hj,hn,ht,hb',hX,hk'⟩,hb,hh,hd,hk,hs⟩,
    Prod.ext hh' rfl⟩

end MX84

