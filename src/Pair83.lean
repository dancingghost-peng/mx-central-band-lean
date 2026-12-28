import Size83
open Finset Filter
noncomputable section
namespace MX83
open MX Real MX79
open MX80 MX81 MX82
open MeasureTheory
open scoped FourierTransform ComplexConjugate
open MX53 (tau tn)
open MX76 (Env slack76 environs)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
variable {H X M N m n p q r g t a b k s w v l u i j d : ℕ}
variable {P Q S : Finset ℕ} {G A B U : ℝ} {c f : ℕ → ℝ}

open MX48 (moduli bands band Qs Ax tile low oriented Perm cut rough)
open MX77 (m0 n0 breadth)
open MX55 (active55 sorted55 perm55)
variable {e : Ax} {a₀ y₀ : Four}
open MX19 (Two times glue out inn roughAxis tile_mem)
def jAxis (H : ℕ) (e : Ax) := roughAxis H (low e).u (2*(low e).u)
def mAxis (H : ℕ) (e : Ax) := roughAxis H (m0 e) (2*m0 e)
def kPairs (H : ℕ) (e : Ax) :=
  roughAxis H (low e).k (2*(low e).k) ×ˢ roughAxis H (low e).j (2*(low e).j)
def kAxis (H : ℕ) (e : Ax) := (kPairs H e).image times
def kStart (e : Ax) := (low e).k*(low e).j
def multiplicity (H : ℕ) (e : Ax) (n : ℕ) :=
  (((kPairs H e).filter (fun z => times z = n)).card:ℝ)

theorem k_limits (hn : n ∈ kAxis H e) :
    0 < n ∧ kStart e ≤ n ∧ n < 4*kStart e ∧ rough (cut H) n := by
  obtain ⟨⟨k,j⟩,h,rfl⟩ := mem_image.mp hn
  obtain ⟨a,b⟩ := mem_product.mp h
  obtain ⟨hk,hk',hk''⟩ := mem_filter.mp a
  obtain ⟨hj,hj',hj''⟩ := mem_filter.mp b
  obtain ⟨kl,kr⟩ := mem_Ico.mp hk
  obtain ⟨jl,jr⟩ := mem_Ico.mp hj
  refine ⟨Nat.mul_pos (Nat.zero_lt_one.trans hk') (Nat.zero_lt_one.trans hj'),
    Nat.mul_le_mul kl jl,?_,MX53.rough_prod hk'' hj''⟩
  exact (Nat.mul_lt_mul_of_lt_of_lt kr jr).trans_eq (by unfold kStart;ring)

theorem k_unique {c d : Two} (h : times c = n) (h' : times d = n)
    (hn : 0<n) (he : c.1=d.1) : c=d := by
  have hc : 0<c.1 := Nat.pos_of_mul_pos_right (show 0<c.1*c.2 by exact hn.trans_eq h.symm)
  apply Prod.ext he
  apply Nat.eq_of_mul_eq_mul_left hc
  exact h.trans (by rw [he]; exact h'.symm)

theorem k_bound (hr : MX53.Room H) (hn : n ∈ kAxis H e) (hl : n ≤ H^3) :
    1 ≤ multiplicity H e n ∧ multiplicity H e n ≤ MX53.B := by
  obtain ⟨hp,_,_,hw⟩ := k_limits hn
  constructor
  · obtain ⟨a,ha,he⟩ := mem_image.mp hn
    have hs := card_pos.mpr (show ((kPairs H e).filter (fun z => times z=n)).Nonempty
      from ⟨a,mem_filter.mpr ⟨ha,he⟩⟩)
    unfold multiplicity
    exact_mod_cast (show 1 ≤ _ from hs)
  unfold multiplicity
  apply le_trans _ (MX53.few (by exact_mod_cast (show 1 < H from hr.big)) hp hl hw)
  apply Nat.cast_le.mpr
  apply card_le_card_of_injOn (fun z => z.1)
  · intro z hz
    have he := (mem_filter.mp hz).2
    exact Nat.mem_divisors.mpr ⟨⟨z.2,he.symm⟩,hp.ne'⟩
  intro c hc d hd he
  exact k_unique (mem_filter.mp hc).2 (mem_filter.mp hd).2 hp he

end MX83

