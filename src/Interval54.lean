import Average54
open Finset Filter
noncomputable section
namespace MX54
open MX MX18 MX19 MX19.Estimate MX48 MX49 MX50 MX53
open scoped FourierTransform ContDiff Classical
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 12000
open Real
variable {H W X i d v Z : ℕ} {hw : 0 < W} {κ : Key}

def allowed (H i : ℕ) (hw : 0 < W) (X : ℕ) (κ : Key) (v : ℕ) :=
  ((cell H i hw X κ).image inn).filter fun a => (times a).Coprime v
theorem mono_digit {a b u w : ℕ} (h : u ≤ w) : digit a b u ≤ digit a b w :=
  Nat.div_le_div_right (Nat.mul_le_mul_left _ h)

theorem between {k j u j' : ℕ} (h : (k,j) ∈ allowed H i hw X κ v)
    (h' : (k,j') ∈ allowed H i hw X κ v) (hl : j ≤ u) (hr : u ≤ j')
    (hu : rough (MX48.cut H) u) (hs : Squarefree u) (hc : u.Coprime (X*v)) :
    (k,u) ∈ allowed H i hw X κ v := by
  obtain ⟨hm,hv⟩ := mem_filter.mp h
  obtain ⟨hm',_⟩ := mem_filter.mp h'
  obtain ⟨x,hx,he⟩ := mem_image.mp hm
  obtain ⟨y,hy,he'⟩ := mem_image.mp hm'
  simp only [inn,Prod.mk.injEq] at he he'
  obtain ⟨rfl,rfl⟩ := he
  obtain ⟨_,rfl⟩ := he'
  obtain ⟨h₁,h₂⟩ := mem_filter.mp hx
  obtain ⟨g₁,g₂⟩ := mem_filter.mp hy
  obtain ⟨hx₀,hx₁⟩ := mem_filter.mp h₁
  obtain ⟨hy₀,_⟩ := mem_filter.mp g₁
  let l := lab H i
  have hk : (l.grid hw).key x = (l.grid hw).key y := h₂.trans g₂.symm
  have ht : l.tag x = l.tag y := congrArg Prod.fst hk
  obtain ⟨hi,hx'⟩ := l.tag_mem hx₀
  have hy' := (l.tag_mem hy₀).2
  rw [←ht] at hy'
  obtain ⟨ha,hb,hj⟩ := tile_mem.mp hx'
  have hj' := (tile_mem.mp hy').2.2
  have hm₁ := mem_Ico.mp (mem_filter.mp hj).1
  have hm₂ := mem_Ico.mp (mem_filter.mp hj').1
  let z : Four := ⟨x.u,u,x.k,x.v⟩
  have hz : z ∈ tileRows H (l.a (l.tag x)) (l.b (l.tag x)) :=
    tile_mem.mpr ⟨ha,hb,mem_filter.mpr ⟨mem_Ico.mpr ⟨hm₁.1.trans hl,hr.trans_lt hm₂.2⟩,
      (mem_filter.mp hj).2.1.trans_le hl,hu⟩⟩
  have hz₁ : z ∈ l.rows := mem_biUnion.mpr ⟨_,hi,hz⟩
  have hz₂ : l.tag z = l.tag x := l.unique _ (l.tag_mem hz₁).1 _ hi z (l.tag_mem hz₁).2 hz
  obtain ⟨hcx,hcv⟩ := Nat.coprime_mul_iff_right.mp hc
  have hz₃ : eligible X z :=
    ⟨Nat.coprime_mul_iff_left.mpr ⟨(Nat.coprime_mul_iff_left.mp hx₁.1).1,hcx⟩,hs⟩
  refine mem_filter.mpr ⟨mem_image.mpr ⟨z,mem_filter.mpr ⟨mem_filter.mpr ⟨hz₁,hz₃⟩,?_⟩,rfl⟩,
    Nat.coprime_mul_iff_left.mpr ⟨(Nat.coprime_mul_iff_left.mp hv).1,hcv⟩⟩
  rw [←h₂]
  change (l.grid hw).key z = (l.grid hw).key x
  simp only [Grid.key,Labels.grid,Prod.mk.injEq,←ht] at hk
  have hd : digit W (l.a (l.tag x)).j u = digit W (l.a (l.tag x)).j x.j :=
    le_antisymm ((mono_digit hr).trans hk.2.1.2.ge) (mono_digit hl)
  simp only [Grid.key,Labels.grid,hz₂,Prod.mk.injEq]
  simp [z,hd]

end MX54
