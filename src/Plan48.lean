import Table48
open Finset
noncomputable section
namespace MX48
open MX MX19
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

open MX18
open scoped ContDiff
structure Scale where
  n : ℕ
  pos : 0 < n
namespace Scale
def bump (s : Scale) : ContDiffBump (5*(s.n:ℝ)/2) :=
  ⟨3*s.n/2, 2*s.n, by have := s.pos; positivity, by
    have : 0 < (s.n:ℝ) := by exact_mod_cast s.pos
    linarith⟩
def test (s : Scale) : Test where
  f x := s.bump x
  sm := Complex.ofRealCLM.contDiff.comp s.bump.contDiff
  cp := s.bump.hasCompactSupport.comp_left (show Complex.ofReal 0 = 0 by simp)
def val (s : Scale) (x : ℕ) := s.bump x
def span (s : Scale) := Icc ((s.n+1)/2) (5*s.n)
theorem inside {s : Scale} {x : ℕ} (h : s.n ≤ x ∧ x ≤ 4*s.n) :
    x ∈ s.span ∧ s.val x = 1 := by
  have h₀ := s.pos
  refine ⟨mem_Icc.mpr ⟨by omega,by omega⟩,s.bump.one_of_mem_closedBall ?_⟩
  rw [Metric.mem_closedBall,Real.dist_eq,abs_le]
  have a : (s.n:ℝ) ≤ x := by exact_mod_cast h.1
  have b : (x:ℝ) ≤ 4*s.n := by exact_mod_cast h.2
  dsimp only [bump]; constructor <;> linarith
theorem vanishes (s : Scale) (x : ℝ) (hx : 2*x ≤ (s.n:ℝ) ∨ 5*(s.n:ℝ) < x) : s.bump x = 0 := by
  apply s.bump.zero_of_le_dist
  rw [Real.dist_eq]
  have hh : 0 ≤ (s.n:ℝ) := by positivity
  dsimp only [bump]
  rcases hx with h | h
  · linarith [neg_le_abs (x-5*(s.n:ℝ)/2)]
  · linarith [le_abs_self (x-5*(s.n:ℝ)/2)]
end Scale
variable {H W X : ℕ}
def sizes (H i : ℕ) := low (dims H i)
def M (H i : ℕ) : Scale := ⟨(sizes H i).u * (sizes H i).v,by dsimp [sizes,low,row]; positivity⟩
def N (H i : ℕ) : Scale := ⟨(sizes H i).k * (sizes H i).j,by dsimp [sizes,low,row]; positivity⟩
def K (H i : ℕ) : Scale := ⟨(sizes H i).k,by dsimp [sizes,low,row]; positivity⟩
def Qs (d : ℕ) : Scale := ⟨2^d,by positivity⟩
def band (Q : Finset ℕ) (d : ℕ) := Q.filter fun q => Nat.log 2 q = d
def bands (Q : Finset ℕ) := Q.image (Nat.log 2)
theorem bands_dis (Q : Finset ℕ) : (bands Q : Set ℕ).PairwiseDisjoint (band Q) := by
  intro i _ j _ hn
  exact disjoint_left.mpr fun _ hi hj => hn ((mem_filter.mp hi).2.symm.trans (mem_filter.mp hj).2)
theorem bands_eq (Q : Finset ℕ) : (bands Q).biUnion (band Q) = Q := by
  ext q
  exact ⟨fun h => by obtain ⟨_,_,he⟩ := mem_biUnion.mp h; exact (mem_filter.mp he).1,
    fun h => mem_biUnion.mpr ⟨_,mem_image_of_mem _ h,mem_filter.mpr ⟨h,rfl⟩⟩⟩
def cell (H i : ℕ) (hw : 0 < W) (X : ℕ) (k : Key) :=
  (((lab H i).grid hw).prune X).cell k
variable {i d : ℕ} {hw : 0 < W} {k : Key} {Q : Finset ℕ}
theorem product_span {a b u v : ℕ} (h : Inside a u) (g : Inside b v) :
    a*b ≤ u*v ∧ u*v ≤ 4*(a*b) := by
  exact ⟨Nat.mul_le_mul h.2.1 g.2.1,(Nat.mul_le_mul h.2.2.le g.2.2.le).trans (by ring_nf; exact le_rfl)⟩
theorem axes_span {x : Four} (h : x ∈ cell H i hw X k) :
    let a := sizes H i
    Inside a.u x.u ∧ Inside a.j x.j ∧ Inside a.k x.k ∧ Inside a.v x.v :=
  ((lab H i).grid hw).span x (mem_filter.mp (mem_filter.mp h).1).1
theorem mspan {m : ℕ} (hm : m ∈ Mset (cell H i hw X k)) :
    m ∈ (M H i).span ∧ (M H i).val m = 1 := by
  obtain ⟨_,hp,rfl⟩ := mem_image.mp hm
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
  obtain ⟨a,_,_,b⟩ := axes_span hx
  exact Scale.inside (product_span a b)
theorem qspan (hq : ∀ q ∈ Q, 1 < q) {q : ℕ} (hm : q ∈ band Q d) :
    q ∈ (Qs d).span.erase 1 ∧ (Qs d).val q = 1 := by
  obtain ⟨he,rfl⟩ := mem_filter.mp hm
  have hh := hq q he
  have ha : 2^Nat.log 2 q ≤ q := Nat.pow_log_le_self 2 (by omega)
  have hb := Nat.lt_pow_succ_log_self (by decide : 1 < 2) q
  rw [pow_succ] at hb
  obtain ⟨hi,hu⟩ := Scale.inside (s:=Qs (Nat.log 2 q)) (x:=q) ⟨ha,by dsimp [Qs]; omega⟩
  exact ⟨mem_erase.mpr ⟨by omega,hi⟩,hu⟩
def cover (H i : ℕ) (hw : 0 < W) (X : ℕ) (k : Key) (hq : ∀ q ∈ Q, 1 < q) (d : ℕ) :
    Cover (cell H i hw X k) (band Q d) where
  qs := (Qs d).span.erase 1
  ms := (M H i).span
  ψ₀ := (Qs d).val
  ψ := (M H i).val
  qsub := fun _ h => (qspan hq h).1
  msub := fun _ h => (mspan h).1
  qhi := fun _ h => (qspan hq h).2.ge
  mhi := fun _ h => (mspan h).2.ge
  qlo := fun _ _ => ContDiffBump.nonneg _
  mlo := fun _ _ => ContDiffBump.nonneg _
theorem smooth (hq : ∀ q ∈ Q, 1 < q) :
    Smooth (cover H i hw X k hq d) (M H i).test := by
  refine ⟨?_,fun _ => rfl,?_,?_⟩
  · intro q h
    obtain ⟨hne,hq'⟩ := mem_erase.mp h
    have := (mem_Icc.mp hq').1
    have : 0 < (Qs d).n := (Qs d).pos
    omega
  · intro m hm
    apply Scale.vanishes
    change m ∉ Icc (((M H i).n+1)/2) (5*(M H i).n) at hm
    rw [mem_Icc] at hm
    rcases (show 2*m ≤ (M H i).n ∨ 5*(M H i).n < m by omega) with h | h
    · left; exact_mod_cast h
    · right; exact_mod_cast h
  · intro m hm
    change Complex.ofReal ((M H i).bump m) = 0
    rw [Scale.vanishes _ _ (Or.inl (by
      have : (m:ℝ) < 0 := by exact_mod_cast hm
      linarith [Nat.cast_nonneg (α:=ℝ) (M H i).n])),Complex.ofReal_zero]
end MX48
