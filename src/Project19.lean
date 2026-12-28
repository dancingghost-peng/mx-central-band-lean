import Prune19
open Finset
noncomputable section
namespace MX19
set_option autoImplicit false
set_option maxHeartbeats 2000000
open MX18
open scoped ContDiff

open MX
open scoped Classical
variable {C : Finset Four} {Q : Finset ℕ} {H W X R : ℕ}

def Independent (C : Finset Four) :=
  ∀ i ∈ C.image inn, ∀ j ∈ C.image inn, (i.1,j.2) ∈ C.image inn
theorem grid_independent (l : Labels H) (hw : 0 < W) (X : ℕ) (key : Key) :
    Independent (((l.grid hw).prune X).cell key) := by
  intro i hi j hj
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hj
  obtain ⟨hx,hkx⟩ := mem_filter.mp hx
  obtain ⟨hy,hky⟩ := mem_filter.mp hy
  obtain ⟨hx,hex⟩ := mem_filter.mp hx
  obtain ⟨hy,hey⟩ := mem_filter.mp hy
  have he : (l.grid hw).key x = (l.grid hw).key y := hkx.trans hky.symm
  have hl : l.tag x = l.tag y := congrArg Prod.fst he
  obtain ⟨hm,ha⟩ := l.tag_mem hx
  have hb := (l.tag_mem hy).2
  rw [← hl] at hb
  let z : Four := ⟨x.u,y.j,x.k,x.v⟩
  have hz : z ∈ tileRows H (l.a (l.tag x)) (l.b (l.tag x)) :=
    tile_mem.mpr ⟨(tile_mem.mp ha).1,(tile_mem.mp ha).2.1,(tile_mem.mp hb).2.2⟩
  have hzs : z ∈ l.rows := mem_biUnion.mpr ⟨_,hm,hz⟩
  have hzt : l.tag z = l.tag x :=
    l.unique _ (l.tag_mem hzs).1 _ hm z (l.tag_mem hzs).2 hz
  have hze : eligible X z := by
    simp only [eligible,inn,times,Nat.coprime_mul_iff_left] at hex hey
    exact ⟨Nat.coprime_mul_iff_left.mpr ⟨hex.1.1,hey.1.2⟩,hey.2⟩
  refine mem_image.mpr ⟨z,mem_filter.mpr ⟨mem_filter.mpr ⟨hzs,hze⟩,?_⟩,rfl⟩
  rw [← hkx]
  change (l.grid hw).key z = (l.grid hw).key x
  simp only [Grid.key,Labels.grid,Prod.mk.injEq,← hl] at he
  simp only [Grid.key,Labels.grid,hzt,Prod.mk.injEq]
  simp [z,he.2.1.2]

abbrev Node := ℤ × ℕ × ℕ
def reps (C : Finset Four) (n : ℕ) :=
  (C.image inn).filter (fun i => times i = n)

def admissible (R : ℕ) (t : Node) (j q : ℕ) :=
  t.2.1%q ∈ units q ∧ (t.2.1:ℤ) = t.2.2*j+t.1*q ∧
  ¬(t.2.1 ≤ t.2.2*j+q*R ∧ t.2.2*j ≤ t.2.1+q*R)
instance (R : ℕ) (t : Node) (j q : ℕ) : Decidable (admissible R t j q) := by
  unfold admissible; infer_instance

def choices (J T : Finset ℕ) (R : ℕ) (t : Node) :=
  (J ×ˢ T).filter fun u => admissible R t u.1 u.2
def proj (x : Rec) := (x.2.2.1,x.j,x.1)
def makeRec (t : Node) (u : Two × Two) : Rec :=
  ⟨u.2.2,t.2.1%u.2.2,u.1,(t.2.2,u.2.1)⟩
def shortAxis (C : Finset Four) := (C.image inn).image Prod.snd
def longAxis (C : Finset Four) := (C.image inn).image Prod.fst
def support2 (h : Cover C Q) (R : ℕ) (t : Node) :=
  reps C t.2.1 ×ˢ choices (shortAxis C) h.qs R t

theorem maps_project {h : Cover C Q} {t : Node} {x : Rec}
    (hx : x ∈ bundle (records h R) t) :
    proj x ∈ support2 h R t ∧ makeRec t (proj x) = x := by
  obtain ⟨hrec,rfl⟩ := mem_filter.mp hx
  have he := (constraints hrec).1
  obtain ⟨hh,hn⟩ := mem_filter.mp hrec
  obtain ⟨hq,hy⟩ := mem_sigma.mp hh
  obtain ⟨hu,hi⟩ := mem_sigma.mp hy
  obtain ⟨ha,hb⟩ := mem_product.mp hi
  have hm : x.n%x.1 = x.2.1 := (mem_filter.mp ha).2.trans
    (Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp hu).1))
  refine ⟨mem_product.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp ha).1,rfl⟩,
    mem_filter.mpr ⟨mem_product.mpr ⟨mem_image_of_mem _ (mem_filter.mp hb).1,hq⟩,
      hm.symm ▸ hu,he,hn⟩⟩,?_⟩
  change (⟨x.1,x.n%x.1,x.2.2.1,(x.k,x.j)⟩ : Rec) = x
  rw [hm]; rfl

theorem maps_back {h : Cover C Q} {t : Node} {u : Two × Two}
    (hc : Independent C) (hk : t.2.2 ∈ longAxis C) (hu : u ∈ support2 h R t) :
    makeRec t u ∈ bundle (records h R) t := by
  rcases t with ⟨r,n,k⟩
  rcases u with ⟨i,j,q⟩
  obtain ⟨hi,hj⟩ := mem_product.mp hu
  obtain ⟨hi,hi'⟩ := mem_filter.mp hi
  obtain ⟨hj,hy,he,hn⟩ := mem_filter.mp hj
  obtain ⟨hj,hq⟩ := mem_product.mp hj
  change times i = n at hi'
  change n%q ∈ units q at hy
  change (n:ℤ) = k*j+r*q at he
  have hq' : 0 < q := Nat.zero_lt_of_lt (mem_range.mp (mem_filter.mp hy).1)
  have he' : k*j ≡ n [MOD q] := by
    rw [Nat.modEq_iff_dvd,Nat.cast_mul,he]
    exact ⟨r,by ring⟩
  have hkj : (k,j) ∈ C.image inn := by
    obtain ⟨a,ha,hk⟩ := mem_image.mp hk
    obtain ⟨b,hb,hj⟩ := mem_image.mp hj
    change a.1 = k at hk
    change b.2 = j at hj
    rw [← hk,← hj]
    exact hc _ ha _ hb
  have h₁ : i ∈ hits C q (n%q) := mem_filter.mpr ⟨hi,by rw [hi',Nat.mod_mod]⟩
  have h₂ : (k,j) ∈ hits C q (n%q) :=
    mem_filter.mpr ⟨hkj,by rw [Nat.mod_mod]; exact he'⟩
  have hf : ¬near q R i (k,j) := by unfold near; rw [hi']; exact hn
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_sigma.mpr ⟨hq,mem_sigma.mpr ⟨hy,
    mem_product.mpr ⟨h₁,h₂⟩⟩⟩,hf⟩,?_⟩
  change (((times i:ℤ)-k*j)/q,times i,k) = (r,n,k)
  rw [hi',show (n:ℤ)-k*j=r*q by linarith,Int.mul_ediv_cancel _ (by omega : (q:ℤ) ≠ 0)]
end MX19
