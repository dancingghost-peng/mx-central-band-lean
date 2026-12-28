import Pairs72
import Full72
open Finset Filter
noncomputable section
namespace MX72
open MX MX19 MX19.Estimate MX19.Estimate.Spec
open MX48 (moduli bands band oriented Perm undo preserve invert tile low cut rough)
open MX55 (active55 tileSum highTile activeTags size routeB routeT routeW sorted55 perm55)
open MX71 (fits hasSingle)
open scoped FourierTransform Classical
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
variable {H d X q n k j c t : ℕ} {e : MX48.Ax} {x : Four}

open Real
open MX53 (Room)
variable {B : ℝ} {y : Four}

def Central (H : ℕ) (B : ℝ) (n : ℕ) :=
  |log n - logScale H/2| ≤ (|B|+430)*log (logScale H)

def centralTags (H : ℕ) (B : ℝ) := (rem H B).filter (pair H)
def singleTags (H : ℕ) (B : ℝ) := (rem H B).filter (fun e => ¬pair H e)

theorem disjoint72 (H : ℕ) (B : ℝ) :
    Disjoint (centralTags H B) (singleTags H B) ∧
    centralTags H B ∪ singleTags H B = rem H B := by
  unfold centralTags singleTags
  constructor
  · exact disjoint_left.mpr fun _ h g => (mem_filter.mp g).2 (mem_filter.mp h).2
  ext i
  simp only [mem_union,mem_filter]
  tauto

theorem rem_left (he : e ∈ rem H B) : e ∈ left H := by
  obtain ⟨h,hn⟩ := mem_filter.mp he
  exact mem_filter.mpr ⟨h,fun g => hn (Or.inl g)⟩

theorem single (he : e ∈ singleTags H B) (hx : x ∈ active55 H (H/2) e) :
    long (sorted55 x) :=
  (select (rem_left (mem_filter.mp he).1) hx).resolve_right (mem_filter.mp he).2

theorem near_pair (a : Room H) {s t : ℕ} (hs : 0 < s) (ht : 0 < t)
    (h : log s ≤ log t) (hp : (H:ℝ)/(logScale H)^20 < (s:ℝ)*t) (hf : ¬Far H B t) :
    |log s - logScale H/2| ≤ (|B|+426)*log (logScale H) ∧
    |log t - logScale H/2| ≤ (|B|+426)*log (logScale H) := by
  have l := a.pos
  have b := a.big
  have hH : (0:ℝ) < H := by exact_mod_cast (show 0 < H by omega)
  have hh := log_lt_log (by positivity) hp
  rw [log_div hH.ne' (by positivity),log_pow,log_mul (by positivity) (by positivity)] at hh
  have h2 := two_log a
  have he : logScale H = log 2 + log H := log_mul (by norm_num) hH.ne'
  have hl := log_nonneg a.oneL
  unfold Far at hf
  push_cast at hh
  constructor <;> apply abs_le.mpr <;> constructor <;> linarith

theorem centered (a : Room H) {s t : ℕ} (hs : 0 < s) (ht : 0 < t)
    (h : |log s - logScale H/2| ≤ (|B|+426)*log (logScale H))
    (h1 : s ≤ 4*t) (h2 : t ≤ 4*s) : Central H B t := by
  have f := log_le_log (by positivity) (by exact_mod_cast h1 : (s:ℝ) ≤ 4*t)
  have g := log_le_log (by positivity) (by exact_mod_cast h2 : (t:ℝ) ≤ 4*s)
  rw [log_mul (by norm_num) (by positivity)] at f g
  have h4 : log 4 = 2*log 2 := by
    rw [show (4:ℝ) = 2*2 by norm_num,log_mul (by norm_num) (by norm_num)]; ring
  obtain ⟨hl,hu⟩ := abs_le.mp h
  unfold Central
  apply abs_le.mpr
  constructor <;> linarith [two_log a,log_nonneg a.oneL]

theorem compare (hx : x ∈ tile H e) (hy : y ∈ tile H e) :
    x.k*x.j ≤ 4*(y.k*y.j) ∧ x.u*x.v ≤ 4*(y.u*y.v) := by
  obtain ⟨⟨u,v⟩,k,j⟩ := tile_mem.mp hx
  obtain ⟨⟨u',v'⟩,k',j'⟩ := tile_mem.mp hy
  have step {l m r : ℕ} (h : m ∈ roughAxis H l (2*l)) (g : r ∈ roughAxis H l (2*l)) :
      m ≤ 2*r :=
    (mem_Ico.mp (mem_filter.mp h).1).2.le.trans (Nat.mul_le_mul_left _ (mem_Ico.mp (mem_filter.mp g).1).1)
  exact ⟨(Nat.mul_le_mul (step k k') (step j j')).trans (by ring_nf;omega),
    (Nat.mul_le_mul (step u u') (step v v')).trans (by ring_nf;omega)⟩

theorem both_large (hx : x ∈ tile H e) : 1 < x.k*x.j ∧ 1 < x.u*x.v := by
  obtain ⟨⟨u,v⟩,k,j⟩ := tile_mem.mp hx
  exact ⟨one_lt_mul_of_lt_of_le (mem_filter.mp k).2.1 (mem_filter.mp j).2.1.le,
    one_lt_mul_of_lt_of_le (mem_filter.mp u).2.1 (mem_filter.mp v).2.1.le⟩

theorem paired (a : Room H) (he : e ∈ centralTags H B) :
    ∃ σ : Perm, ∀ y ∈ tile H (oriented e σ),
      Central H B (y.k*y.j) ∧ Central H B (y.u*y.v) := by
  obtain ⟨he',σ,x,hx,hb⟩ := mem_filter.mp he
  have hn := (mem_filter.mp he').2
  have hf : ¬ Far H B (x.k*x.j) := fun h => hn (Or.inr ⟨σ,x,hx,hb,h⟩)
  obtain ⟨hm,hlo,_⟩ := mem_filter.mp hx
  have hp : (H:ℝ)/(logScale H)^20 < (↑(x.u*x.v):ℝ)*↑(x.k*x.j) := by
    rw [mul_comm,←Nat.cast_mul,←Four.prod]
    exact Nat.lt_of_floor_lt hlo
  obtain ⟨ht,hs⟩ := both_large hm
  have hpr : 1 < x.prod := one_lt_mul_of_lt_of_le ht hs.le
  have lv := log_pos (by exact_mod_cast hpr : (1:ℝ) < x.prod)
  have h := hb.side
  unfold MX48.slope at h
  rw [←add_div,le_div_iff₀ lv] at h
  have h₁ : 0 < x.j := Nat.pos_of_ne_zero (right_ne_zero_of_mul (by omega : x.k*x.j ≠ 0))
  have h₂ : 0 < x.k := Nat.pos_of_ne_zero (left_ne_zero_of_mul (by omega : x.k*x.j ≠ 0))
  have h₃ := Nat.zero_lt_of_lt hs
  have h₄ := Nat.zero_lt_of_lt ht
  have cmp : log ↑(x.u*x.v) ≤ log ↑(x.k*x.j) := by
    rw [Four.prod,Nat.cast_mul,log_mul (by positivity) (by positivity)] at h
    rw [Nat.cast_mul x.k x.j,log_mul (by positivity) (by positivity)] at h ⊢
    linarith
  obtain ⟨hl,hr⟩ := near_pair a h₃ h₄ cmp hp hf
  refine ⟨σ,?_⟩
  intro y hy
  obtain ⟨ht',hs'⟩ := both_large hy
  obtain ⟨g1,g2⟩ := compare hm hy
  obtain ⟨g3,g4⟩ := compare hy hm
  exact ⟨centered a h₄ (Nat.zero_lt_of_lt ht') hr g1 g3,
    centered a h₃ (Nat.zero_lt_of_lt hs') hl g2 g4⟩
end MX72
