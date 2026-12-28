import Charts19
import Envelope
open Finset
noncomputable section
namespace MX48
open MX MX19
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

abbrev Ax := Fin 4 → ℕ
abbrev Perm := Equiv.Perm (Fin 4)
def vec (x : Four) : Ax := ![x.u,x.j,x.k,x.v]
def row (u : Ax) : Four := ⟨u 0,u 1,u 2,u 3⟩
@[simp] theorem recover (x : Four) : row (vec x) = x := rfl
@[simp] theorem axes (u : Ax) : vec (row u) = u := by
  funext i; fin_cases i <;> rfl
def undo (σ : Perm) (x : Four) := row (vec x ∘ σ)
theorem invert (σ : Perm) (x : Four) : undo σ (undo σ.symm x) = x := by
  simp [undo,Function.comp_def]
theorem inj (σ : Perm) : Function.Injective (undo σ) :=
  Function.LeftInverse.injective (g:=undo σ.symm) (invert σ.symm)
theorem prod_vec (x : Four) : x.prod = ∏ i, vec x i := by
  simp [Four.prod, Fin.prod_univ_succ,vec]
  ring
theorem preserve (σ : Perm) (x : Four) : (undo σ x).prod = x.prod := by
  rw [prod_vec,prod_vec x,undo,axes]
  exact Equiv.prod_comp σ (vec x)
def low (e : Ax) := row (fun i => 2^(e i))
def high (e : Ax) := row (fun i => 2*2^(e i))
def tile (H : ℕ) (e : Ax) := tileRows H (low e) (high e)
def key (x : Four) : Ax := fun i => Nat.log 2 (vec x i)
theorem tile_key {H : ℕ} {e : Ax} {x : Four} (hx : x ∈ tile H e) : key x = e := by
  have step (m k : ℕ) (hm : m ∈ roughAxis H (2^k) (2*2^k)) : Nat.log 2 m = k := by
    obtain ⟨hl,hu⟩ := mem_Ico.mp (mem_filter.mp hm).1
    exact Nat.log_eq_of_pow_le_of_lt_pow hl (by rw [pow_succ']; exact hu)
  obtain ⟨⟨a,d⟩,c,b⟩ := tile_mem.mp hx
  funext i
  fin_cases i
  · exact step _ _ a
  · exact step _ _ b
  · exact step _ _ c
  · exact step _ _ d
def slope (x : Four) (n : ℕ) := Real.log n / Real.log x.prod
def region (x : Four) : Prop :=
  let t := slope x x.u
  let z := slope x x.j
  let b := slope x x.k
  let v := slope x x.v
  Box t z b v ∧ t ≤ z ∧ t < 1822/10000 ∧ 2399/10000 < z ∧ z < 2901/10000 ∧
    2726/10000 < b ∧ b < 3151/10000 ∧ 2726/10000 < v ∧ v < 3248/10000
def oriented (e : Ax) (σ : Perm) : Ax := e ∘ σ.symm
def useful (H : ℕ) (e : Ax) (σ : Perm) : Prop :=
  ∃ x ∈ tile H (oriented e σ), Labels.lower H < x.prod ∧ x.prod ≤ H/2 ∧ region x
def chosen (H : ℕ) (e : Ax) : Perm :=
  if h : ∃ σ, useful H e σ then h.choose else Equiv.refl _
def exponents (H : ℕ) := Fintype.piFinset fun _ : Fin 4 => range (Nat.log 2 H + 1)
def indices (H : ℕ) :=
  ((exponents H).filter (fun e => ∃ σ, useful H e σ)).image Encodable.encode
def uncode (i : ℕ) : Ax := (Encodable.decode (α:=Ax) i).getD 0
@[simp] theorem decode (e : Ax) : uncode (Encodable.encode e) = e := by
  simp [uncode,Encodable.encodek]
theorem idcode {H i : ℕ} (hi : i ∈ indices H) : Encodable.encode (uncode i) = i := by
  obtain ⟨e,_,rfl⟩ := mem_image.mp hi
  rw [decode]
theorem counted (H : ℕ) : (indices H).card ≤ (Nat.log 2 H+1)^4 := by
  unfold indices
  refine card_image_le.trans ((card_filter_le _ _).trans ?_)
  simp [exponents, Fintype.card_piFinset]
def σ (H i : ℕ) := chosen H (uncode i)
def dims (H i : ℕ) := oriented (uncode i) (σ H i)
theorem witness {H i : ℕ} (hi : i ∈ indices H) : useful H (uncode i) (σ H i) := by
  obtain ⟨e,he,rfl⟩ := mem_image.mp hi
  have h := (mem_filter.mp he).2
  rw [σ,decode,chosen,dif_pos h]
  exact h.choose_spec
def lab (H i : ℕ) : Labels H where
  I := {i}
  a := fun _ => low (dims H i)
  b := fun _ => high (dims H i)
  scale := by intro j _; dsimp [low,high,row]; exact ⟨⟨by positivity,le_rfl⟩,
    ⟨by positivity,le_rfl⟩,⟨by positivity,le_rfl⟩,by positivity,le_rfl⟩
  unique := by intro j hj k hk _ _ _; exact (mem_singleton.mp hj).trans (mem_singleton.mp hk).symm
variable {H W : ℕ}
def part (H : ℕ) (hw : 0 < W) (i : ℕ) :=
  ((lab H i).actual hw).rows.image (undo (σ H i))
theorem member {hw : 0 < W} {x : Four} {i : ℕ} :
    x ∈ part H hw i ↔ ∃ y ∈ tile H (dims H i), Labels.lower H < y.prod ∧ y.prod ≤ H/2 ∧
      undo (σ H i) y = x := by
  simp only [part,Labels.actual,Grid.active,Labels.grid,Labels.rows,lab, singleton_biUnion,mem_image,
    mem_filter,tile]
  grind
theorem original_key {hw : 0 < W} {x : Four} {i : ℕ} (h : x ∈ part H hw i) : key x = uncode i := by
  obtain ⟨y,hy,_,_,rfl⟩ := member.mp h
  have he := tile_key hy
  funext j
  simp only [key,undo,axes,Function.comp_apply]
  change key y (σ H i j) = _
  rw [he,dims,oriented,Function.comp_apply,Equiv.symm_apply_apply]
theorem distinct (H : ℕ) (hw : 0 < W) : (indices H : Set ℕ).PairwiseDisjoint (part H hw) := by
  intro i hi j hj hn
  apply disjoint_left.mpr
  intro x ha hb
  exact hn ((idcode hi).symm.trans ((congrArg Encodable.encode
    ((original_key ha).symm.trans (original_key hb))).trans (idcode hj)))
def table (H : ℕ) (hw : 0 < W) : Support H where
  rows := (indices H).biUnion (part H hw)
  valid := by
    intro x hx
    obtain ⟨i,_,hx⟩ := mem_biUnion.mp hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    obtain ⟨hu,hj,hk,hv,hl,ht⟩ := ((lab H i).actual hw).valid y hy
    have ha (j : Fin 4) : Rough ((H:ℝ)^(13/100:ℝ)) (vec y j) := by
      fin_cases j
      · exact hu
      · exact hj
      · exact hk
      · exact hv
    dsimp only
    rw [preserve]
    exact ⟨ha (σ H i 0),ha (σ H i 1),ha (σ H i 2),ha (σ H i 3),hl,ht⟩
def charts (H : ℕ) (hw : 0 < W) : Charts (table H hw) hw :=
  ⟨indices H,lab H,fun i => undo (σ H i),fun _ _ => inj _,fun _ _ => preserve _,distinct H hw,rfl⟩
end MX48
