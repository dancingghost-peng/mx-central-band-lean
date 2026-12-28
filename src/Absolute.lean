import ShellCost
open Finset MeasureTheory
noncomputable section
namespace MX18
set_option autoImplicit false
set_option maxHeartbeats 1800000

theorem harmonic_level {d P n : ℕ} (hd : 0 < d) (hp : 0 < P) (hc : P.Coprime d)
    (S : Finset ℕ) (h : ∀ c ∈ S, 0 < c ∧ c < 2^n ∧ P ∣ c) :
    ∑ c ∈ S, (c.gcd d:ℝ)/c ≤ n * (2*(d.divisors.card:ℝ)/P) := by
  have ht : ∀ c ∈ S, Nat.log 2 c ∈ range n := by
    intro c hcs
    exact mem_range.mpr (Nat.log_lt_of_lt_pow (h c hcs).1.ne' (h c hcs).2.1)
  rw [← sum_fiberwise_of_maps_to ht (fun c => (c.gcd d:ℝ)/c)]
  apply (sum_le_card_nsmul (range n) _ (2*(d.divisors.card:ℝ)/P) ?_).trans
  · simp
  intro k _
  apply dyadic_weight (M:=2^k) (by positivity) hp hd hc
  intro c hcs
  obtain ⟨hm,rfl⟩ := mem_filter.mp hcs
  have hu := Nat.lt_pow_succ_log_self (by decide : 1 < (2:ℕ)) c
  rw [pow_succ'] at hu
  exact ⟨Nat.pow_log_le_self _ (h c hm).1.ne',hu.le,(h c hm).2.2⟩

/-- The index can be a lattice, a disjoint union of Poisson series, or
an arbitrary subset. Only the map to (c,u,v,z) must be injective. -/
structure Lattice (b : Scale) (P d e : ℕ) (a : ℤ) (ι : Type) where
  c : ι → ℕ
  pt : ι → Point
  level : ∀ i, 0 < c i ∧ P ∣ c i
  lift : ∀ i, Lift b.r (c i) d e a (pt i)
  inj : ∀ i i', c i = c i' → pt i = pt i' → i = i'

structure RangeData (b : Scale) (P d e N L : ℕ) : Prop where
  hp : 1 < P
  hd : 0 < d
  h1 : P.Coprime b.r
  h2 : P.Coprime d
  h3 : P.Coprime e
  hN : 2*(b.r:ℝ)*b.R/b.Y ≤ N
  hL : 2*b.R ≤ (2:ℝ)^L

namespace Lattice
variable {b : Scale} {P d e N L : ℕ} {a : ℤ} {ι : Type}
    {K : ℝ → ℂ} {C : ℝ} (f : Lattice b P d e a ι)

def shell (i : ι) := b.bin (f.c i) (f.pt i)
def output (K : ℝ → ℂ) (p q : Test) (i : ι) := b.term K p q (f.c i) (f.pt i)

def rate (b : Scale) (d P N L : ℕ) (A : ℝ) :=
  ((L:ℝ)+1)*(2*(d.divisors.card:ℝ)/P)*b.fee A N

theorem by_shell (h : BK K C) (p q : Test) (g : RangeData b P d e N L)
    (j : ℕ) (F : Finset ι) (hs : ∀ i ∈ F, f.shell i = j) :
    ∑ i ∈ F, ‖f.output K p q i‖ ≤ rate b d P N L (testCost p q C) * (1/2:ℝ)^j := by
  classical
  let A := testCost p q C
  have ha : 0 ≤ A := cost_pos p q C
  have hR := b.hR
  have h0 : 0 ≤ b.fee A N := by unfold Scale.fee; positivity
  have hC : ∀ c ∈ F.image f.c, 0 < c ∧ c < 2^(L+j) ∧ P ∣ c := by
    intro c hc
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hc
    refine ⟨(f.level i).1,?_,(f.level i).2⟩
    have hh := (b.limits (hs i hi : b.bin (f.c i) (f.pt i) = j)).1
    have hj : (f.c i:ℝ) < 2^(L+j) := by
      rw [pow_add]
      exact hh.trans_le ((le_of_eq (by ring : 2*(2:ℝ)^j*b.R = 2*b.R*2^j)).trans
        (mul_le_mul_of_nonneg_right g.hL (by positivity)))
    exact_mod_cast hj
  have hc := harmonic_level g.hd (by have := g.hp; omega : 0 < P) g.h2 _ hC
  rw [← sum_fiberwise_of_maps_to (s:=F) (t:=F.image f.c)
    (fun i hi => mem_image_of_mem f.c hi) (fun i => ‖f.output K p q i‖)]
  calc
    _ ≤ ∑ c ∈ F.image f.c, ((c.gcd d:ℝ)/c)*(b.fee A N / ((2:ℝ)^j)^2) := by
      apply sum_le_sum
      intro c hcm
      let G := F.filter (fun i => f.c i = c)
      have hh (i : ι) (hi : i ∈ G) := (mem_filter.mp hi).2
      have hi : Set.InjOn f.pt G := fun i h1 i' h2 => f.inj _ _ ((hh i h1).trans (hh i' h2).symm)
      have he : ∑ l ∈ G.image f.pt, ‖b.term K p q c l‖ = ∑ i ∈ G, ‖f.output K p q i‖ := by
        rw [sum_image hi]
        apply sum_congr rfl
        intro i hm
        rw [output,hh i hm]
      rw [← he]
      apply b.per_modulus (e:=e) (a:=a) h p q g.hp (hC c hcm).1 (hC c hcm).2.2
        g.h1 g.h2 g.h3 g.hN j
      intro l hl
      obtain ⟨i,hj,rfl⟩ := mem_image.mp hl
      rw [← hh i hj]
      exact ⟨f.lift i,hs i (mem_filter.mp hj).1⟩
    _ ≤ _ := by
      rw [← sum_mul]
      refine (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ b.fee A N / ((2:ℝ)^j)^2)).trans ?_
      have hj : ((L+j:ℕ):ℝ) ≤ ((L:ℝ)+1)*2^j := by
        push_cast
        have he : (j:ℝ) ≤ 2^j := by exact_mod_cast j.lt_two_pow_self.le
        nlinarith [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n:=j)]
      unfold rate
      rw [div_pow,one_pow]
      refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hj
        (by positivity : 0 ≤ 2*(d.divisors.card:ℝ)/P)) (by positivity : 0 ≤ b.fee A N / ((2:ℝ)^j)^2)).trans ?_
      unfold A
      exact le_of_eq (by field_simp)

theorem finite_bound (h : BK K C) (p q : Test) (g : RangeData b P d e N L)
    (F : Finset ι) :
    ∑ i ∈ F, ‖f.output K p q i‖ ≤ 2 * rate b d P N L (testCost p q C) := by
  let n := F.sup f.shell + 1
  have hs (i : ι) (hi : i ∈ F) : f.shell i ∈ range n :=
    mem_range.mpr (Nat.lt_succ_of_le (le_sup hi))
  rw [← sum_fiberwise_of_maps_to hs (fun i => ‖f.output K p q i‖)]
  apply (sum_le_sum (s:=range n) (fun j _ => f.by_shell h p q g j
    (F.filter (fun i => f.shell i = j)) (fun i hi => (mem_filter.mp hi).2))).trans
  rw [← mul_sum, mul_comm (2:ℝ)]
  apply mul_le_mul_of_nonneg_left (sum_geometric_two_le n)
  have := cost_pos p q C
  have := b.hR
  unfold rate Scale.fee
  positivity

theorem absolute (h : BK K C) (p q : Test) (g : RangeData b P d e N L) :
    Summable (f.output K p q) ∧
    ∑' i, ‖f.output K p q i‖ ≤ 2 * rate b d P N L (testCost p q C) :=
  ⟨(summable_of_sum_le (fun _ => norm_nonneg _) (f.finite_bound h p q g)).of_norm,
   Real.tsum_le_of_sum_le (fun _ => norm_nonneg _) (f.finite_bound h p q g)⟩
end Lattice
end MX18
