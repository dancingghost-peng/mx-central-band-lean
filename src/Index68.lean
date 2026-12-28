import Match68
import ColumnReview67
import Forward42
open Finset Filter MeasureTheory Real
noncomputable section
namespace MX68
open MX MX18 MX19 MX19.Estimate MX19.Estimate.Spec MX49 MX58 MX67
open scoped FourierTransform Classical
set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 16000
variable {N j x y : ℕ} {L η ξ Z : ℝ} {sg : ℤ} {s : Seeds32}

variable {a : Sources31} {ε K : ℝ}
local notation "Slot" => MX19.Estimate.Spec.Disc

variable (m : a.Match N sg) (i : Slot N)

def origin (a : Sources31) (sg : ℤ) (i : Slot N) (k : ℕ)
    (hk : k ∈ (a.native i).shell sg i.1) : a.Origins N sg :=
  a.ungroup sg ⟨i,⟨k,hk⟩⟩

def idx (k : ℕ) := if hk : k ∈ (a.native i).shell sg i.1 then
  (m.enum (origin a sg i k hk)).val.2 else 0

theorem idx_inj :
    Set.InjOn (idx m i) ↑((a.native i).shell sg i.1) := by
  intro k hk l hl e
  change k ∈ (a.native i).shell sg i.1 at hk
  change l ∈ (a.native i).shell sg i.1 at hl
  rw [idx,idx,dif_pos hk,dif_pos hl] at e
  have g : m.enum (origin a sg i k hk) = m.enum (origin a sg i l hl) :=
    Subtype.ext (Prod.ext ((m.hol (origin a sg i k hk)).trans (m.hol (origin a sg i l hl)).symm) e)
  exact congrArg (fun v : a.Origins N sg => v.val.1) (m.enum.injective g)

theorem idx_cap (k : ℕ) (hk : k ∈ (a.native i).shell sg i.1) :
    idx m i k ∈ (a.atQ N i.2.2).capSet (4*ht58 i.1) := by
  let u := origin a sg i k hk
  let p := m.enum u
  rw [idx,dif_pos hk]
  have ht : p.val.1 = i.2.2 := m.hol u
  change p.val.2 ∈ (a.atQ N i.2.2).capSet _
  rw [← ht,Modes31.cap_mem]
  refine ⟨p.property.1,?_⟩
  have g := ((a.native i).cap_mem.mp ((a.native i).cap_of_keep
    ((a.native i).shell_mem.mp hk))).2
  have hg : (4:ℝ)*2^i.1 ≤ 4*ht58 i.1 := by
    unfold ht58
    linarith [pow_pos (by norm_num : (0:ℝ)<2) i.1]
  change (if (m.enum u).val.1 then ((a.atQ N (m.enum u).val.1).k
    (m.enum u).val.2:ℝ) ≤ _ else (a.atQ N (m.enum u).val.1).ν (m.enum u).val.2 ≤ _)
  rw [m.weight u,m.spec u,m.hol u]
  change (if i.2.2 then ((a.native i).k k:ℝ) ≤ _ else (a.native i).ν k ≤ _)
  split
  next h => rw [if_pos h] at g; exact g.trans hg
  next h => rw [if_neg h] at g; exact g.trans (pow_le_pow_left₀ (by positivity) hg _)

def twistRow (k : ℕ) : ℂ := if hk : k ∈ (a.native i).shell sg i.1 then
  star (m.phase (origin a sg i k hk)) else 1

theorem idx_unit (k : ℕ) : ‖twistRow m i k‖ = 1 := by
  unfold twistRow
  split <;> simp [m.unit]

theorem idx_coeff (b : a.Budget ε K) (sf : Squarefree N)
    (k : ℕ) (hk : k ∈ (a.native i).shell sg i.1) (n : ℕ) (hn : 0 < n) :
    (a.books31 b sg sf).coefficient i k n =
      twistRow m i k * (a.atQ N i.2.2).rho (idx m i k) n := by
  let u := origin a sg i k hk
  rw [twistRow,idx,dif_pos hk,dif_pos hk]
  have eq : (a.atQ N i.2.2).rho (m.enum u).val.2 n =
      m.phase u * a.lifted (k,i.2) n := by
    convert m.rho31 sf u hn using 1
    rw [m.hol]
    all_goals rfl
  rw [eq,←mul_assoc,Complex.star_def,Complex.conj_mul',m.unit]
  simp [a.lifted_eq b sf sg i k hk hn]

theorem idx_sieve (b : a.Budget ε K) (sf : Squarefree N)
    (hl : K ≤ L) (S : Finset ℕ) (F : ℝ) (band : Band S F) (hf : 1/2 ≤ F) (v : ℕ → ℂ)
    (m₀ : a.Match N sg) :
    col2 ((a.native i).shell sg i.1) ((a.books31 b sg sf).coefficient i) S 1 v ≤
      2*L*((4*ht58 i.1)^2+F^(1+Estimate.allowance ε)/N)*MX58.energy S v := by
  obtain ⟨C,hC,h⟩ := b.sieve
  rw [MX67Review.reindex (a.atQ N i.2.2) (idx_inj m₀ i)
    (phase:=twistRow m₀ i) (fun k _ => idx_unit m₀ i k)
    (fun k hk n hn => idx_coeff m₀ i b sf k hk n (band.pos n hn)) v]
  exact MX67Review.rightColumn _ (h N sf i.2.2) (hC.trans hl) i.1
    (image_subset_iff.mpr (idx_cap m₀ i)) S F band hf v

end MX68
