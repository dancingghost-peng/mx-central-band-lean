import Price55
import Rule55
import Slope55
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

def excluded (H : ℕ) (e : Ax) := ¬∃ σ, useful H e σ
def tags (H : ℕ) := (exponents H).filter (excluded H)
def activeTags (H : ℕ) := (tags H).filter fun e =>
  ∃ n, Labels.lower H < n ∧ n ≤ H/2 ∧ ∃ x ∈ full H n, key x = e

def passes (x : Four) :=
  routes (MX48.slope x x.u) (MX48.slope x x.j) (MX48.slope x x.k) (MX48.slope x x.v)

theorem outside {x : Four} (hx : x ∈ full H n) (hl : Labels.lower H < n) (ht : n ≤ H/2)
    (he : excluded H (key x)) : passes (sorted55 x) := by
  have hp : (sorted55 x).prod = n := (perm_prod x).trans (mem_full.mp hx).1
  have hm := sorted_tile hx
  obtain ⟨hs,ha⟩ := slopes (by rw [hp];omega) hm
  obtain ⟨h₁,h₂,h₃⟩ := ordered x
  by_contra hn
  exact he ⟨(perm55 x).symm,sorted55 x,hm,by rwa [hp],by rwa [hp],
    envelope hs ha h₁ h₂ h₃ hn⟩

theorem reach_tag {x : Four} (hx : x ∈ full H n) (hl : Labels.lower H < n) (ht : n ≤ H/2) :
    x ∉ (fixed H).rows ↔ key x ∈ activeTags H := by
  rw [fixed,complete _ hx hl ht]
  exact ⟨fun h => mem_filter.mpr ⟨mem_filter.mpr ⟨reaches hx (by omega),h⟩,n,hl,ht,x,hx,rfl⟩,
    fun h => (mem_filter.mp (mem_filter.mp h).1).2⟩

theorem witness55 {e : Ax} (he : e ∈ activeTags H) :
    ∃ x ∈ tile H e, Labels.lower H < x.prod ∧ x.prod ≤ H/2 ∧ passes (sorted55 x) := by
  obtain ⟨h,n,hl,ht,x,hx,rfl⟩ := mem_filter.mp he
  have hp := (mem_full.mp hx).1
  refine ⟨x,?_,by rwa [hp],by rwa [hp],outside hx hl ht (mem_filter.mp h).2⟩
  obtain ⟨_,a,b,c,d⟩ := mem_full.mp hx
  have on (m : ℕ) (g : Rough (cut H) m) :
      m ∈ roughAxis H (2^Nat.log 2 m) (2*2^Nat.log 2 m) :=
    mem_filter.mpr ⟨mem_Ico.mpr ⟨Nat.pow_log_le_self 2 (by have := g.1;omega),
      by rw [←pow_succ']; exact Nat.lt_pow_succ_log_self (by decide : 1 < 2) _⟩,g⟩
  exact tile_mem.mpr ⟨⟨on _ a,on _ d⟩,on _ c,on _ b⟩

theorem tag_count (H : ℕ) : (activeTags H).card ≤ (Nat.log 2 H+1)^4 := by
  unfold activeTags tags
  apply (card_filter_le ..).trans
  apply (card_filter_le ..).trans
  simp [exponents,Fintype.card_piFinset]

theorem outside_all {e : Ax} (he : e ∈ activeTags H) {x : Four}
    (hx : x ∈ tile H e) (hl : Labels.lower H < x.prod) (ht : x.prod ≤ H/2) :
    x ∉ (fixed H).rows ∧ passes (sorted55 x) := by
  obtain ⟨⟨a,b⟩,c,d⟩ := tile_mem.mp hx
  have h : x ∈ full H x.prod := mem_full.mpr ⟨rfl,(mem_filter.mp a).2,(mem_filter.mp d).2,
    (mem_filter.mp c).2,(mem_filter.mp b).2⟩
  have hh : key x ∈ activeTags H := (tile_key hx).symm ▸ he
  exact ⟨(reach_tag h hl ht).mpr hh,outside h hl ht (mem_filter.mp (mem_filter.mp hh).1).2⟩

end MX55
