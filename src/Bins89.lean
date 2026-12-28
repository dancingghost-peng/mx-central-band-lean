import Scale89
open Finset Filter Real
noncomputable section
namespace MX89
open MX MX19 MX48 MX53
open scoped Classical Topology
set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 16000
variable {H X q t l n d m p v i j r k N : ℕ} {Q S : Finset ℕ} {B Z : ℝ}

def key (H p : ℕ) := ⌊T H*log p⌋₊
def pool (H : ℕ) := (Icc 1 H).filter fun (p : ℕ) =>
    p.Prime ∧ Zed H < (p:ℝ) ∧ (p:ℝ) ≤ cut H
def band (H i : ℕ) := (pool H).filter fun p => key H p = i
def indices (H : ℕ) := (pool H).image (key H)
def left (H i : ℕ) := if h : (band H i).Nonempty then (band H i).min' h else 0
def right (H i : ℕ) := if h : (band H i).Nonempty then (band H i).max' h else 0

theorem inBand (hp : p ∈ band H i) :
    0<p ∧ p≤H ∧ p.Prime ∧ Zed H < (p:ℝ) ∧ (p:ℝ)≤cut H ∧ key H p=i := by
  obtain ⟨h,e⟩ := mem_filter.mp hp
  obtain ⟨h,u,w,v⟩ := mem_filter.mp h
  exact ⟨(mem_Icc.mp h).1,(mem_Icc.mp h).2,u,w,v,e⟩

theorem key_mono (a : Scale H) (hp : 0<p) (hv : p≤v) : key H p ≤ key H v :=
  Nat.floor_mono (mul_le_mul_of_nonneg_left
    (log_le_log (by positivity : (0:ℝ)<p) (Nat.cast_le.mpr hv)) (by linarith [a.th] : 0 ≤ T H))

theorem ends (hi : i ∈ indices H) :
    left H i ∈ band H i ∧ right H i ∈ band H i ∧
    ∀ p ∈ band H i, left H i ≤ p ∧ p ≤ right H i := by
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hi
  have h : (band H (key H v)).Nonempty := ⟨v,mem_filter.mpr ⟨hv,rfl⟩⟩
  rw [left,right,dif_pos h,dif_pos h]
  exact ⟨min'_mem ..,max'_mem ..,fun p hp => ⟨min'_le _ _ hp,le_max' _ _ hp⟩⟩

theorem complete (a : Scale H) (hi : i ∈ indices H) :
    band H i = MX79.PrimeBand (left H i) (right H i) := by
  obtain ⟨l,u,w⟩ := ends hi
  obtain ⟨hl,_,_,zl,_,el⟩ := inBand l
  obtain ⟨_,hu,_,_,zu,eu⟩ := inBand u
  ext p
  constructor
  · exact fun hp => mem_filter.mpr ⟨mem_Icc.mpr (w p hp),(inBand hp).2.2.1⟩
  intro hp
  obtain ⟨hp,pr⟩ := mem_filter.mp hp
  obtain ⟨v,t⟩ := mem_Icc.mp hp
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hl.trans_le v,t.trans hu⟩,
    pr,zl.trans_le (Nat.cast_le.mpr v),(Nat.cast_le.mpr t).trans zu⟩,?_⟩
  exact le_antisymm ((key_mono a (hl.trans_le v) t).trans eu.le)
    (el.ge.trans (key_mono a hl v))

theorem spacing (a : Scale H) (hp : p ∈ band H i) (hv : v ∈ band H i) :
    ((v:ℝ)-p)*T H ≤ v ∧ v ≤ 2*p := by
  obtain ⟨hp,_,_,_,_,he⟩ := inBand hp
  obtain ⟨hv,_,_,_,_,hf⟩ := inBand hv
  have ht : 0<T H := by linarith [a.th]
  have pp : (1:ℝ) ≤ p := by exact_mod_cast hp
  have vv : 0<(v:ℝ) := by positivity
  have hl := Nat.floor_le (mul_nonneg ht.le (log_nonneg pp))
  change (key H p:ℝ) ≤ _ at hl
  have hh := Nat.lt_floor_add_one (T H*log v)
  change _ < (key H v:ℝ)+1 at hh
  rw [he] at hl;rw [hf] at hh
  have h1 : T H*(log v-log p) ≤ 1 := by linarith
  have ha := log_le_sub_one_of_pos (by positivity : 0 < (p:ℝ)/v)
  rw [log_div (by positivity) vv.ne'] at ha
  have hb : T H*(1-(p:ℝ)/v) ≤ 1 :=
    (mul_le_mul_of_nonneg_left (by linarith : 1-(p:ℝ)/v ≤ log v-log p) ht.le).trans h1
  field_simp at hb
  have hw : ((v:ℝ)-p)*T H ≤ v := by linarith
  refine ⟨hw,?_⟩
  by_cases he : v ≤ p
  · omega
  have hvp : (p:ℝ) ≤ v := by exact_mod_cast (by omega : p≤v)
  have : (v:ℝ) ≤ 2*p := by nlinarith [a.th]
  exact_mod_cast this

theorem countBins (a : Scale H) : ((indices H).card:ℝ) ≤ logScale H ^ 82 := by
  let K := ⌊T H * log H⌋₊
  have sub : indices H ⊆ range (K+1) := by
    intro i hi
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hi
    obtain ⟨l,u⟩ := mem_Icc.mp (mem_filter.mp hp).1
    exact mem_range.mpr (Nat.lt_succ_of_le (key_mono a l u))
  have h := (Nat.cast_le (α:=ℝ)).mpr (card_le_card sub)
  rw [card_range,Nat.cast_add,Nat.cast_one] at h
  have ht : 0 ≤ T H := by linarith [a.th]
  have he := Nat.floor_le (mul_nonneg ht (by linarith [a.room.one] : 0 ≤ log H))
  have hl := mul_le_mul_of_nonneg_left a.room.lo ht
  rw [show 82=80+2 by decide,pow_add]
  change _ ≤ T H * logScale H^2
  have : logScale H+1 ≤ logScale H^2 := by nlinarith [a.room.large]
  change (K:ℝ) ≤ _ at he
  linarith [mul_le_mul_of_nonneg_left this ht,a.th]
end MX89
