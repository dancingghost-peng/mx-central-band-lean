import Statement88
open Finset Filter Real
noncomputable section
namespace MX88
open MX MX19 MX48 MX19.Estimate.Spec
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 4600000
set_option maxRecDepth 22000
variable {H X t n q r i u : ℕ} {B : ℝ}
variable {a x : Vec r}


variable {d : ℕ}

/-- Uncentered discrepancy envelope, for the free divisor function or any f. -/
def envelope (f : ℕ → ℝ) (M : ℕ → ℕ → ℝ) (N q : ℕ) :=
  (insert 0 (((Icc 0 N) ×ˢ MX86.classes q).image
    (fun p => |MX86.raw f p.1 q p.2 - M q p.1|))).max' (insert_nonempty ..)

theorem env_nonneg (f : ℕ → ℝ) (M : ℕ → ℕ → ℝ) (N q : ℕ) :
    0 ≤ envelope f M N q := le_max' _ 0 (mem_insert_self ..)

theorem env_hit {N a : ℕ} (f : ℕ → ℝ) (M : ℕ → ℕ → ℝ) (hu : u ≤ N)
    (ha : a ∈ MX86.classes q) : |MX86.raw f u q a - M q u| ≤ envelope f M N q := by
  unfold envelope
  apply le_max'
  apply mem_insert_of_mem
  apply mem_image.mpr
  exact ⟨(u,a),mem_product.mpr ⟨mem_Icc.mpr ⟨Nat.zero_le _,hu⟩,ha⟩,rfl⟩

theorem cp_hit (hq : 1 < q) (hx : X.Coprime q) (he : d*n%q=X%q) :
    d.Coprime q ∧ n.Coprime q := by
  let hm := (MX86.class_mem (by omega : 0 < q) X).mpr hx
  rw [←he, MX86.class_mem (by omega : 0 < q), Nat.coprime_mul_iff_left] at hm
  exact hm

theorem unit_move (hq : 1 < q) (hd : d.Coprime q) (X n : ℕ) :
    residue X q (d*n) = residue (MX19.root X q d) q n := by
  have eq : d*n%q=X%q ↔ n%q=MX19.root X q d%q :=
    ⟨fun h => Nat.ModEq.cancel_left_of_coprime hd.symm
      ((show d*n ≡ X [MOD q] from h).trans (MX19.root_eq hq hd).symm),
     fun h => (Nat.ModEq.mul_left d (show n ≡ MX19.root X q d [MOD q] from h)).trans (MX19.root_eq hq hd)⟩
  have dc : (d*n).Coprime q ↔ n.Coprime q :=
    Nat.coprime_mul_iff_left.trans (and_iff_right hd)
  simp only [residue,eq,dc]

theorem zero_move (hq : 1 < q) (hx : X.Coprime q) (hd : ¬ d.Coprime q) (n : ℕ) :
    residue X q (d*n) = 0 := by
  have hh : ¬ d*n%q=X%q := fun e => hd (cp_hit hq hx e).1
  simp [residue,hh,Nat.coprime_mul_iff_left,hd]

def line88 (f : ℕ → ℝ) (X d q u : ℕ) :=
  ∑ v ∈ Icc 1 (u/d), f v * residue X q (d*v)
def strip88 (f : ℕ → ℝ) (X d q l t : ℕ) :=
  line88 f X d q t - line88 f X d q l

theorem moved (f : ℕ → ℝ) (M : ℕ → ℕ → ℝ) (X d : ℕ) {Q : Finset ℕ} {l : ℕ}
    (hq : ∀ q ∈ Q, 1 < q ∧ X.Coprime q) (ht : t ≤ H) (hl : l ≤ H) :
    normQ Q (fun q => strip88 f X d q l t) ≤ 4*∑ q ∈ Q, envelope f M (H/d) q := by
  let U := Q.filter fun q => d.Coprime q
  have hu (q : ℕ) (h : q ∈ U) := hq q (mem_filter.mp h).1
  have eq : normQ Q (fun q => strip88 f X d q l t) =
      ∑ q ∈ U, |MX86.centered f (t/d) q (MX19.root X q d) -
        MX86.centered f (l/d) q (MX19.root X q d)| := by
    unfold normQ
    unfold U
    rw [sum_filter]
    apply sum_congr rfl
    intro q h
    by_cases hd : d.Coprime q
    · rw [if_pos hd]
      simp only [strip88,line88,MX86.centered,unit_move (hq q h).1 hd]
    simp [hd,strip88,line88,zero_move (hq q h).1 (hq q h).2 hd]
  rw [eq]
  refine (MX86.two_ends f U (fun q => MX19.root X q d) (t/d) (l/d) M
    (fun q => envelope f M (H/d) q) ?_ ?_).trans ?_
  · intro q h
    exact ⟨(Nat.zero_lt_one.trans (hu q h).1),
      (cp_hit (hu q h).1 (hu q h).2 (MX19.root_eq (hu q h).1 (mem_filter.mp h).2)).2⟩
  · intro q h u ht' a ha
    apply env_hit _ _ _ ha
    rcases mem_insert.mp ht' with rfl|h'
    · exact Nat.div_le_div_right hl
    rw [mem_singleton.mp h']
    exact Nat.div_le_div_right ht
  exact mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => env_nonneg ..) (by norm_num)

theorem truncated (f : ℕ → ℝ) (b : ℕ → ℝ) (M : ℕ → ℕ → ℝ) (X : ℕ)
    (S : Finset ℕ) {Q : Finset ℕ} {l : ℕ}
    (hq : ∀ q ∈ Q, 1 < q ∧ X.Coprime q) (ht : t ≤ H) (hl : l ≤ H) :
    normQ Q (fun q => ∑ d ∈ S, b d * strip88 f X d q l t) ≤
      ∑ d ∈ S, |b d| * (4 * ∑ q ∈ Q, envelope f M (H/d) q) := by
  unfold normQ
  refine (sum_le_sum fun q _ => abs_sum_le_sum_abs (fun d => b d * strip88 f X d q l t) S).trans ?_
  rw [sum_comm]
  apply sum_le_sum
  intro d _
  simp only [abs_mul,←mul_sum]
  exact mul_le_mul_of_nonneg_left (moved f M X d hq ht hl) (abs_nonneg _)
end MX88
#print axioms MX88.truncated
