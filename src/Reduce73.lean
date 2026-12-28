import Support73
import Fiber73
open Finset Filter
noncomputable section
namespace MX73
open MX MX19 MX19.Estimate 
open MX48 (moduli bands band oriented Perm undo preserve invert tile low cut rough)
open MX55 (active55 tileSum highTile activeTags size routeB routeT routeW sorted55 perm55)
open MX71 (fits hasSingle)
open scoped FourierTransform Classical
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
variable {H d X q n k j c t : ℕ} {e : MX48.Ax} {x : Four}

open MX72 (keep D centralTags pack okP err)
open MX53 (Room tau tn)
open Real
variable {P V Q : Finset ℕ} {v w : ℕ} {B : ℝ}

variable {l u R Z W : ℕ}

def liftD (H X t : ℕ) (B : ℝ) (d p : ℕ) :=
  ∑ e ∈ centralTags H B, |D H X t (d*p) e - D H X t d e/p|

def changes (H X t : ℕ) (B : ℝ) (l u R Z : ℕ) :=
  ∑ d ∈ allowed X l u R Z, ∑ p ∈ primes X d R Z, liftD H X t B d p

def old (H X t : ℕ) (B : ℝ) (l u R Z : ℕ) :=
  ∑ d ∈ allowed X l u R Z, table H X t B d

theorem crude {p : ℕ} (H X t : ℕ) (B : ℝ) (d : ℕ) :
    table H X t B (d*p) ≤ liftD H X t B d p + table H X t B d/p := by
  rw [table,liftD,table,sum_div,←sum_add_distrib]
  apply sum_le_sum
  intro e _
  have h := abs_sub_abs_le_abs_sub (D H X t (d*p) e) (D H X t d e/p)
  rw [abs_div,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) p)] at h
  linarith

theorem prime_recip (hr : 0 < R) (X d Z : ℕ) :
    (∑ p ∈ primes X d R Z, 1/(p:ℝ)) ≤ 1+log Z := by
  have ha := harmonic_le_one_add_log Z
  simp only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] at ha
  simp only [one_div]
  apply le_trans _ ha
  apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => by positivity)
  intro p hp
  obtain ⟨h1,h2⟩ := mem_Icc.mp (mem_filter.mp hp).1
  exact mem_Icc.mpr ⟨hr.trans_le h1,h2⟩

theorem union_upper (A : Finset ℕ) (J : ℕ → Finset ℕ) (f : ℕ → ℝ) (hn : ∀ w, 0 ≤ f w) :
    (∑ w ∈ A.biUnion J, f w) ≤ ∑ d ∈ A, ∑ w ∈ J d, f w := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    have hs : (insert i S).biUnion J = J i ∪ S.biUnion J := by
      ext x; simp
    rw [hs,sum_insert hi]
    have he : (∑ w ∈ J i ∪ S.biUnion J, f w) + (∑ w ∈ J i ∩ S.biUnion J, f w) =
        (∑ w ∈ J i, f w) + ∑ w ∈ S.biUnion J, f w := sum_union_inter
    have hp : 0 ≤ ∑ w ∈ J i ∩ S.biUnion J, f w := sum_nonneg fun _ _ => hn _
    linarith only [he,hp,ih]

theorem from_smaller (H X t : ℕ) (B : ℝ) (hr : 0 < R) (l u Z : ℕ) :
    (∑ w ∈ index X l u R Z, table H X t B w) ≤
      changes H X t B l u R Z + (1+log Z)*old H X t B l u R Z := by
  unfold changes old
  rw [mul_sum,←sum_add_distrib]
  apply le_trans (b:=∑ d ∈ allowed X l u R Z,
      ∑ w ∈ (primes X d R Z).image (fun p => d*p), table H X t B w)
  · exact union_upper _ _ _ (fun _ => nt ..)
  apply sum_le_sum
  intro d hd
  have hu := (mem_filter.mp hd).2.1
  rw [sum_image (fun x _ y _ h => Nat.eq_of_mul_eq_mul_left hu h)]
  apply le_trans (b:=∑ p ∈ primes X d R Z, (liftD H X t B d p + table H X t B d / p))
  · exact sum_le_sum fun _ _ => crude .. 
  rw [sum_add_distrib]
  apply add_le_add_right
  apply le_trans _ (mul_le_mul_of_nonneg_right (prime_recip hr X d Z) (nt ..))
  rw [sum_mul]
  exact le_of_eq (sum_congr rfl fun p _ => by ring)
end MX73
