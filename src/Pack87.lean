import Central87
import Tags87
import Density72
open Finset Real
noncomputable section
namespace MX87
open MX
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 16000

variable {H X r Z : ℕ} {α : Type} {Q : Finset ℕ}
def mass87 (H r : ℕ) := (2*MX72.Y/logScale H)^r * H

/-- A fixed ordering, one distinguished prime, and r other integer axes.
    The inclusion is one-sided; the actual product interval may be ragged. -/
structure Placement (A : Central H X) (T : Finset α) (r : ℕ) where
  label : ℕ → α
  point : ℕ → Fin r → ℕ
  first : α → ℕ
  U : α → Fin r → ℕ
  placed : ∀ i ∈ A.I, label i ∈ T ∧ A.J i = first (label i) ∧
    ∀ j, point i j ∈ MX72.seg H (2*U (label i) j)
  inject : Set.InjOn (fun i => (label i,point i)) ↑A.I
  vol : ∀ t ∈ T, first t * (∏ j, U t j) ≤ H

theorem mass87_nonneg (a : MX53.Room H) (r : ℕ) : 0 ≤ mass87 H r := by
  have hp := a.pos
  have hb := zero_lt_one.trans_le MX53.bp
  unfold mass87 MX72.Y
  positivity

theorem product87 (a : MX53.Room H) (J : ℕ) (U : Fin r → ℕ)
    (h : J * (∏ j, U j) ≤ H) :
    ((Fintype.piFinset fun j => MX72.seg H (2*U j)).card:ℝ) * J ≤ mass87 H r := by
  have hp := a.pos
  have hb := zero_lt_one.trans_le MX53.bp
  have hy : 0 < MX72.Y := by unfold MX72.Y;positivity
  rw [Fintype.card_piFinset,Nat.cast_prod]
  have hbnd (j : Fin r) : ((MX72.seg H (2*U j)).card:ℝ) ≤
      (2*MX72.Y/logScale H)*(U j:ℝ) :=
    (MX72.density a (by positivity)).trans (by apply le_of_eq;ring)
  refine (mul_le_mul_of_nonneg_right (prod_le_prod (fun _ _ => Nat.cast_nonneg _)
    (fun j _ => hbnd j)) (Nat.cast_nonneg J)).trans ?_
  rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,mul_assoc,mul_comm _ (J:ℝ)]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast h) (by positivity)

theorem volume87 (a : MX53.Room H) {A : Central H X} {T : Finset α}
    (f : Placement A T r) : ∑ i ∈ A.I, (A.J i:ℝ) ≤ T.card * mass87 H r := by
  let W := fun t => Fintype.piFinset (fun j => MX72.seg H (2*f.U t j))
  let g := fun i => (f.label i,f.point i)
  let F := T.biUnion fun t => (W t).image fun x => (t,x)
  have hs : A.I.image g ⊆ F := by
    intro y hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    exact mem_biUnion.mpr ⟨_,(f.placed i hi).1,mem_image.mpr
      ⟨f.point i,Fintype.mem_piFinset.mpr (f.placed i hi).2.2,rfl⟩⟩
  have he : ∑ i ∈ A.I, (A.J i:ℝ) = ∑ x ∈ A.I.image g, (f.first x.1:ℝ) := by
    rw [sum_image f.inject]
    exact sum_congr rfl fun i hi => congrArg Nat.cast (f.placed i hi).2.1
  rw [he]
  refine (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)).trans ?_
  have dis : (T : Set α).PairwiseDisjoint (fun t => (W t).image fun x => (t,x)) := by
    intro t _ u _ h
    apply disjoint_left.mpr
    intro y hy hy'
    obtain ⟨x,_,rfl⟩ := mem_image.mp hy
    obtain ⟨z,_,hh⟩ := mem_image.mp hy'
    exact h (Prod.mk.inj hh).1.symm
  unfold F
  rw [sum_biUnion dis,←nsmul_eq_mul,←sum_const]
  apply sum_le_sum
  intro t ht
  rw [sum_image (show Set.InjOn (fun x : Fin r → ℕ => (t,x)) (↑(W t) : Set (Fin r → ℕ)) from fun _ _ _ _ h => (Prod.mk.inj h).2)]
  simp only [sum_const,nsmul_eq_mul]
  exact product87 a (f.first t) (f.U t) (f.vol t ht)

theorem aggregate (bt : Brun87) (a : MX53.Room H) (s : MX49.Small H 1) (hX : X ≤ 2*H)
    (hq : Q ⊆ Icc 1 H) (hz : 1 < Z) (hl : 1 ≤ log Z) (hm : log H ≤ Z)
    {R : ℕ} {A : Central H X} (hr : ∀ m ∈ Icc 1 (2*H), A.fiberCount m ≤ R)
    {T : Finset α} (f : Placement A T r) {N : ℝ} (hn : (T.card:ℝ) ≤ N) :
    A.cost Q ≤ N * mass87 H r * pay87 H Z + R*charge87 H*loss87 H := by
  apply (A.price bt a s hX hq hz hl hm hr).trans
  have hp : 0 ≤ pay87 H Z := by
    have : 0 ≤ log Z := by linarith
    unfold pay87 MX75.budgetPhi loss87
    positivity
  exact add_le_add_left (mul_le_mul_of_nonneg_right ((volume87 a f).trans
    (mul_le_mul_of_nonneg_right hn (mass87_nonneg a r))) hp) _
end MX87
#print axioms MX87.aggregate
