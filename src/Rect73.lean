import Euler72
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

namespace Shift
variable {A : Finset ℕ} {M N p r : ℕ}


open MX72 (roughs)
theorem divisors (a : Room H) (hn : 0 < n) (hu : n ≤ H^3) :
    (((roughs H).filter (fun d => d ∣ n)).card:ℝ) ≤ MX53.B := by
  let S := (roughs H).filter (fun d => d ∣ n)
  have hl : S.lcm id ∣ n := Finset.lcm_dvd (fun d hd => (mem_filter.mp hd).2)
  have hp := Nat.pos_of_dvd_of_pos hl hn
  have hr : rough (cut H) (S.lcm id) := by
    intro p h
    obtain ⟨hpp,hd,_⟩ := Nat.mem_primeFactors.mp h
    obtain ⟨d,hm,hv⟩ := (hpp.prime.dvd_finsetProd_iff id).mp (hd.trans (Finset.lcm_dvd_prod S id))
    obtain ⟨ht,_⟩ := mem_filter.mp hm
    obtain ⟨he,hf⟩ := mem_filter.mp ht
    exact hf p (Nat.mem_primeFactors.mpr ⟨hpp,hv,(show 0 < d from (mem_Icc.mp he).1).ne'⟩)
  have hsub : S ⊆ (S.lcm id).divisors :=
    fun _ h => Nat.mem_divisors.mpr ⟨Finset.dvd_lcm h,hp.ne'⟩
  have h3 := (Nat.le_of_dvd hn hl).trans hu
  exact (Nat.cast_le.mpr (card_le_card hsub)).trans
    (MX53.few (by exact_mod_cast (show 1 < H from a.big)) hp h3 hr)



def inputs (A : Finset ℕ) (X m w : ℕ) :=
  A.filter fun n => Nat.ModEq w (m*n) X

def box (M : ℕ) (A : Finset ℕ) (X w : ℕ) :=
  ((Icc 1 (3*M)) ×ˢ A).filter fun u => Nat.ModEq w (u.1*u.2) X

def mul (u : ℕ × ℕ) := u.1*u.2

structure Block (H M N : ℕ) (A : Finset ℕ) : Prop where
  m : 0 < M
  n : 0 < N
  prod : 6*M*N ≤ H^3
  size : A ⊆ Icc 1 (2*N)
  rough : A ⊆ roughs H

theorem prod_size (b : Block H M N A) {u : ℕ × ℕ} (hu : u ∈ box M A X w) :
    0 < mul u ∧ mul u ≤ 6*M*N := by
  obtain ⟨hm,hn⟩ := mem_product.mp (mem_filter.mp hu).1
  obtain ⟨hm',hm''⟩ := mem_Icc.mp hm
  obtain ⟨hn',hn''⟩ := mem_Icc.mp (b.size hn)
  exact ⟨Nat.mul_pos hm' hn',(Nat.mul_le_mul hm'' hn'').trans (by apply le_of_eq;ring)⟩

theorem fiber (a : Room H) (b : Block H M N A)
    (hn : n ∈ (box M A X w).image mul) :
    (((box M A X w).filter (fun u => mul u = n)).card:ℝ) ≤ MX53.B := by
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hn
  obtain ⟨hp,hh⟩ := prod_size b hu
  apply le_trans _ (divisors a hp (hh.trans b.prod))
  apply Nat.cast_le.mpr
  apply card_le_card_of_injOn Prod.snd
  · intro z hz
    obtain ⟨hm,he⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨b.rough (mem_product.mp (mem_filter.mp hm).1).2,
      he ▸ (show z.2 ∣ mul z from dvd_mul_left _ _)⟩
  rintro ⟨m,i⟩ hi ⟨l,j⟩ hj he
  change i=j at he
  subst j
  have hh' : i ≠ 0 := right_ne_zero_of_mul (by
    change mul (m,i) ≠ 0
    rw [(mem_filter.mp hi).2];exact hp.ne')
  have h : m*i = l*i := (mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm
  rw [Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hh') h]

theorem class_size {s : Finset ℕ} (hw : 0 < w) (hi : ∀ n ∈ s, n ≤ N)
    (hc : ∀ i ∈ s, ∀ j ∈ s, Nat.ModEq w i j) :
    (s.card:ℝ) ≤ N/(w:ℝ)+1 := by
  have h : s.card ≤ (range (N/w+1)).card := by
    apply card_le_card_of_injOn (fun i => i/w)
    · exact fun i hi' => mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (hi i hi')))
    intro i h₁ j h₂ he
    have hg : i%w=j%w := hc i h₁ j h₂
    change i/w = j/w at he
    exact (Nat.mod_add_div i w).symm.trans (by rw [hg,he,Nat.mod_add_div])
  rw [card_range] at h
  apply (Nat.cast_le.mpr h).trans
  rw [Nat.cast_add,Nat.cast_one]
  exact add_le_add_left Nat.cast_div_le _

theorem rectangle (a : Room H) (b : Block H M N A) (X : ℕ) (hw : 0 < w) :
    (∑ m ∈ Icc 1 (3*M), ((inputs A X m w).card:ℝ)) ≤
      MX53.B * (6*M*N/(w:ℝ)+1) := by
  have hs : (∑ m ∈ Icc 1 (3*M), ((inputs A X m w).card:ℝ)) =
      ∑ _u ∈ box M A X w, (1:ℝ) := by
    rw [box,sum_filter,sum_product]
    apply sum_congr rfl
    intro m _
    rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one];rfl
  have h := class_size (s:=(box M A X w).image mul) (N:=6*M*N) hw (by
    intro n hn;obtain ⟨u,hu,rfl⟩ := mem_image.mp hn;exact (prod_size b hu).2) (by
    intro i hi j hj
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hi
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hj
    exact (mem_filter.mp hu).2.trans (mem_filter.mp hz).2.symm)
  push_cast at h
  rw [hs,←sum_fiberwise_of_maps_to (g:=mul) (t:=(box M A X w).image mul)
    (fun _ hh => mem_image_of_mem _ hh)]
  apply le_trans (b:=∑ _n ∈ (box M A X w).image mul, MX53.B)
  · apply sum_le_sum
    intro n hn
    rw [sum_const,nsmul_eq_mul,mul_one]
    exact fiber a b hn
  rw [sum_const,nsmul_eq_mul,mul_comm]
  exact mul_le_mul_of_nonneg_left h (by linarith [MX53.bp])
end Shift
end MX73
