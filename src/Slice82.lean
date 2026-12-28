import Select82
import Equal82
open Finset Filter
noncomputable section
namespace MX82
open MX Real MX79
open MX80 MX81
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

variable {z : Block}
def flat (H : ℕ) (B : ℝ) (g : ℕ) :=
  (plane H B).filter fun i => i.1.gcd i.2 = g
def units (H : ℕ) (B : ℝ) (g : ℕ) :=
  (plane H B).filter fun i => (g*i.1,g*i.2) ∈ plane H B ∧ i.1.Coprime i.2
def down (i : Site) : Site := (left i.1 i.2,right i.1 i.2)
def up (g : ℕ) (i : Site) : Site := (g*i.1,g*i.2)
theorem gcd_up {i : Site} (hi : i.1.Coprime i.2) :
    (up g i).1.gcd (up g i).2 = g := by
  rw [up,Nat.gcd_mul_left,hi.gcd_eq_one,mul_one]
theorem down_up {i : Site} (hg : 0<g) (hi : i.1.Coprime i.2) :
    down (up g i) = i := by
  unfold down left right
  rw [gcd_up hi,up,Nat.mul_div_cancel_left _ hg,Nat.mul_div_cancel_left _ hg]

theorem down_map {i : Site} (hi : i ∈ flat H B g) :
    down i ∈ units H B g ∧ up g (down i) = i := by
  obtain ⟨ha,hg⟩ := mem_filter.mp hi
  obtain ⟨hx,hy⟩ := mem_product.mp ha
  obtain ⟨hp,hs,ht,hq,hd,_⟩ := params (space_pos hx) (space_pos hy)
  have he : up g (down i) = i := by
    rw [←hg]; exact Prod.ext hq.symm hd.symm
  refine ⟨mem_filter.mpr ⟨mem_product.mpr ⟨?_,?_⟩,?_,Nat.coprime_div_gcd_div_gcd hp⟩,he⟩
  · exact mem_Icc.mpr ⟨hs,(Nat.div_le_self _ _).trans (mem_Icc.mp hx).2⟩
  · exact mem_Icc.mpr ⟨ht,(Nat.div_le_self _ _).trans (mem_Icc.mp hy).2⟩
  · change up g (down i) ∈ _
    rwa [he]

theorem reindex (hg : 0<g) (F : Site → ℝ) :
    ∑ i ∈ flat H B g, F i = ∑ i ∈ units H B g, F (up g i) := by
  refine sum_bij' (fun i _ => down i) (fun i _ => up g i)
    (fun _ hi => (down_map hi).1) ?_ (fun _ hi => (down_map hi).2) ?_ ?_
  · intro i hi
    obtain ⟨_,hh,hu⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨hh,gcd_up hu⟩
  · intro i hi
    exact down_up hg (mem_filter.mp hi).2.2
  · intro i hi
    rw [(down_map hi).2]

end MX82

