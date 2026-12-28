import Pack87
import Table87
import Transfer87
import Mathlib.Data.Fin.Tuple.Sort
open Finset Filter Real
noncomputable section
namespace MX88
open MX MX19 MX48 MX19.Estimate.Spec
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 18000
variable {H X t n q r i u : ℕ} {B : ℝ}
abbrev Vec (r : ℕ) := Fin r → ℕ
def mul (x : Vec r) := ∏ i, x i
def cube (s : Fin r → Finset ℕ) : Finset (Vec r) := Fintype.piFinset s
def evals (s : Fin r → Finset ℕ) (g : ℕ → ℝ) := ∑ x ∈ cube s, g (mul x)
def axes (H : ℕ) (a : Vec r) (i : Fin r) := roughAxis H (2^a i) (2*2^a i)
def basic (H : ℕ) := roughAxis H 1 (H+1)
def words (H r : ℕ) := cube (fun _ : Fin r => basic H)
def tags (H r : ℕ) := cube (fun _ : Fin r => MX75.bins H)
def dy (x : Vec r) : Vec r := fun i => Nat.log 2 (x i)
def window (H t n : ℕ) := Labels.lower H < n ∧ n ≤ t
instance (H t n : ℕ) : Decidable (window H t n) := by unfold window;infer_instance
def raw (H X t q n : ℕ) := if window H t n then residue X q n else 0
def hit (H X t q : ℕ) := MX83.interval83 H X t q
def charge (H X t : ℕ) (a : Vec r) (q : ℕ) := evals (axes H a) (hit H X t q)
def normQ (Q : Finset ℕ) (f : ℕ → ℝ) := ∑ q ∈ Q, |f q|

theorem cmem {x : Vec r} {s : Fin r → Finset ℕ} : x ∈ cube s ↔ ∀ i, x i ∈ s i :=
  Fintype.mem_piFinset

theorem head (s : Fin (r+1) → Finset ℕ) (g : ℕ → ℝ) :
    evals s g = ∑ j ∈ s 0, evals (fun i : Fin r => s i.succ) (fun m => g (j*m)) := by
  unfold evals
  rw [←sum_product']
  refine sum_bij' (fun x _ => (x 0,Fin.tail x)) (fun p _ => Fin.cons p.1 p.2) ?_ ?_ ?_ ?_ ?_
  · intro x h
    exact mem_product.mpr ⟨cmem.mp h _,cmem.mpr (fun i => cmem.mp h i.succ)⟩
  · rintro ⟨j,x⟩ h
    obtain ⟨a,b⟩ := mem_product.mp h
    apply cmem.mpr
    intro i
    cases i using Fin.cases with
    | zero => simpa using a
    | succ i => simpa using cmem.mp b i
  · exact fun _ _ => Fin.cons_self_tail _
  · rintro ⟨j,x⟩ _;simp
  · intro x h
    unfold mul
    rw [Fin.prod_univ_succ]
    rfl

theorem perm (s : Fin r → Finset ℕ) (g : ℕ → ℝ) (σ : Equiv.Perm (Fin r)) :
    evals s g = evals (s ∘ σ) g := by
  unfold evals
  refine sum_bij' (fun x _ => x ∘ σ) (fun x _ => x ∘ σ.symm) ?_ ?_ ?_ ?_ ?_
  · exact fun x h => cmem.mpr (fun i => cmem.mp h (σ i))
  · intro x h
    exact cmem.mpr fun i => by simpa [Function.comp] using cmem.mp h (σ.symm i)
  · intro x _;ext i;simp
  · intro x _;ext i;simp
  · intro x _;exact congrArg g (Equiv.prod_comp σ x).symm

theorem zeroth (s : Fin 0 → Finset ℕ) (g : ℕ → ℝ) : evals s g = g 1 := by
  have e : cube s = {fun _ => 0} := by
    ext x
    rw [cmem,mem_singleton]
    exact iff_of_true (by intro i;exact i.elim0) (Subsingleton.elim _ _)
  simp [evals,e,mul]

theorem bmem : n ∈ basic H ↔ 1<n ∧ n≤H ∧ rough (cut H) n := by
  rw [basic,roughAxis,mem_filter,mem_Ico]
  change (1 ≤ n ∧ n < H+1) ∧ 1<n ∧ rough (cut H) n ↔ _
  grind

theorem expand (r : ℕ) (hn : 0<n) (hu : n ≤ H) :
    (MX48.F (cut H)^r) n = evals (fun _ : Fin r => basic H) (fun v => if v=n then 1 else 0) := by
  induction r generalizing n with
  | zero => simp [zeroth,ArithmeticFunction.one_apply,eq_comm]
  | succ r ih =>
    rw [pow_succ',ArithmeticFunction.mul_apply,head]
    let T := n.divisorsAntidiagonal.filter fun p => p.1 ∈ basic H
    have ha {p : ℕ × ℕ} (h : p ∈ n.divisorsAntidiagonal) :
        p.1 ≤ H ∧ 0 < p.2 ∧ p.2 ≤ H := by
      have he := (Nat.mem_divisorsAntidiagonal.mp h).1
      have ht : 0 < p.1*p.2 := he.symm ▸ hn
      exact ⟨(Nat.le_mul_of_pos_right _ (Nat.pos_of_mul_pos_left ht)).trans (he.le.trans hu),
        Nat.pos_of_mul_pos_left ht,(Nat.le_mul_of_pos_left _ (Nat.pos_of_mul_pos_right ht)).trans (he.le.trans hu)⟩
    have eq : (∑ p ∈ n.divisorsAntidiagonal, MX48.F (cut H) p.1 * (MX48.F (cut H)^r) p.2) =
        ∑ p ∈ T, (MX48.F (cut H)^r) p.2 := by
      rw [show T = n.divisorsAntidiagonal.filter (fun p => p.1 ∈ basic H) from rfl,sum_filter]
      apply sum_congr rfl
      intro p h
      simp [MX48.F,bmem,(ha h).1]
    rw [eq]
    let D := (basic H).filter (· ∣ n)
    have hD : T.image Prod.fst = D := by
      ext d
      rw [mem_image]
      constructor
      · rintro ⟨⟨j,m⟩,h,rfl⟩
        obtain ⟨h,hj⟩ := mem_filter.mp h
        exact mem_filter.mpr ⟨hj,m,(Nat.mem_divisorsAntidiagonal.mp h).1.symm⟩
      · intro h
        obtain ⟨hj,m,he⟩ := mem_filter.mp h
        exact ⟨(d,m),mem_filter.mpr ⟨Nat.mem_divisorsAntidiagonal.mpr ⟨he.symm,hn.ne'⟩,hj⟩,rfl⟩
    let g := fun j => evals (fun _ : Fin r => basic H) (fun v => if j*v=n then (1:ℝ) else 0)
    change _ = ∑ j ∈ basic H, g j
    rw [←sum_subset (show D ⊆ basic H from filter_subset _ _) (f:=g) (by
      intro j hj h
      exact sum_eq_zero fun x _ => if_neg (fun e => h (mem_filter.mpr ⟨hj,_,e.symm⟩))),←hD]
    have hi : Set.InjOn Prod.fst (↑T : Set (ℕ × ℕ)) := by
      rintro ⟨i,j⟩ a ⟨k,l⟩ b e
      change i=k at e
      subst k
      have h := (Nat.mem_divisorsAntidiagonal.mp (mem_filter.mp a).1).1
      have h' := (Nat.mem_divisorsAntidiagonal.mp (mem_filter.mp b).1).1
      have hp := (bmem.mp (mem_filter.mp a).2).1
      change 1 < i at hp
      exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left (by omega : 0 < i) (h.trans h'.symm))
    rw [sum_image hi]
    apply sum_congr rfl
    intro p h
    obtain ⟨h,hp⟩ := mem_filter.mp h
    obtain ⟨_,l,u⟩ := ha h
    rw [ih l u]
    apply sum_congr rfl
    intro x _
    dsimp
    have e : p.1*mul x=n ↔ mul x=p.2 := by
      rw [←(Nat.mem_divisorsAntidiagonal.mp h).1]
      exact mul_right_inj' (by have := (bmem.mp hp).1;omega)
    simp [e]

theorem origin (r : ℕ) (ht : t ≤ H) :
    MX86.test H X t q (MX48.F (cut H)^r) =
    ∑ x ∈ words H r, raw H X t q (mul x) := by
  change (∑ i ∈ range t, large H (i+1) ((MX48.F (cut H)^r) (i+1)) * residue X q (i+1)) = _
  have he (i : ℕ) (hi : i ∈ range t) :
      large H (i+1) ((MX48.F (cut H)^r) (i+1)) * residue X q (i+1) =
      ∑ x ∈ words H r, if mul x=i+1 then raw H X t q (mul x) else 0 := by
    have hi' := mem_range.mp hi
    rw [expand r (by omega) (by omega)]
    unfold large evals words
    by_cases hv : Labels.lower H < i+1
    · rw [if_pos hv,sum_mul]
      apply sum_congr rfl
      intro x _
      by_cases eq : mul x=i+1
      · simp [eq,raw,window,hv,Nat.succ_le_of_lt hi']
      simp [eq]
    · rw [if_neg hv,zero_mul]
      symm
      apply sum_eq_zero
      intro x _
      by_cases eq : mul x=i+1
      · simp [eq,raw,window,hv]
      simp [eq]
  rw [sum_congr rfl he,sum_comm]
  apply sum_congr rfl
  intro x hx
  by_cases hv : window H t (mul x)
  · obtain ⟨a,b⟩ := hv
    rw [sum_eq_single_of_mem (mul x-1) (mem_range.mpr (by omega))]
    · rw [if_pos (by omega)]
    · intro i _ hi;exact if_neg (by omega)
  simp [raw,hv]
end MX88
