import Pair83
import Prime83
import Gap83
import Shape83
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

open MX48 (slope)

theorem k_whole (h : MX53.Room H) (ha : a₀ ∈ tile H e) (ht : a₀.prod ≤ H)
    (hn : n ∈ kAxis H e) :
    1 ≤ multiplicity H e n ∧ multiplicity H e n ≤ MX53.B := by
  obtain ⟨⟨_,_⟩,a,b⟩ := MX19.tile_mem.mp ha
  have h₁ : kStart e ≤ a₀.k*a₀.j := Nat.mul_le_mul
    (mem_Ico.mp (mem_filter.mp a).1).1 (mem_Ico.mp (mem_filter.mp b).1).1
  have h₂ : a₀.k*a₀.j ≤ a₀.prod :=
    Nat.le_mul_of_pos_right _ (Nat.zero_lt_one.trans (MX72.both_large ha).2)
  have h₃ := (k_limits hn).2.2.1
  have h₄ : 4 ≤ H^2 := by have := h.big; nlinarith
  apply k_bound h hn
  apply le_trans (b:=4*H) (by omega)
  rw [pow_succ]
  exact Nat.mul_le_mul_right H h₄

structure Setup (H t : ℕ) (B : ℝ) (e : Ax) (y : Four) : Prop where
  live : y ∈ active55 H t e
  box : MXB72.BBox 0 (slope y y.u) (slope y y.j+slope y y.k) (slope y y.v)
  short : slope y y.u ≤ 9/50
  prime : ∀ p ∈ jAxis H e, p.Prime
  mult : ∀ n ∈ kAxis H e, 1 ≤ multiplicity H e n ∧ multiplicity H e n ≤ MX53.B
  far : MX72.Far H (breadth H) (y.k*y.j*y.u)
  gap : ∀ X d, d ∈ bands (moduli H X B) →
    m0 e ≤ (Qs d).n ∧ logScale H^400 ≤ (n0 e:ℝ)/(Qs d).n

theorem setup83 (h : Stage H B) (hb : B ≤ breadth H) (he : e ∈ MX78.stayed H t)
    (ht : t ≤ H/2) (hx : a₀ ∈ active55 H t e) :
    Setup H t B (oriented e (perm55 a₀).symm) (sorted55 a₀) := by
  obtain ⟨hl,hs⟩ := shape83 h.room he ht hx
  have hf := (MX78.other h.room he ht hx).2
  have hy : sorted55 a₀ ∈ active55 H t (oriented e (perm55 a₀).symm) :=
    MX71.reindex (perm55 a₀).symm hx
  obtain ⟨hm,_,hp⟩ := mem_filter.mp hy
  have hu : (sorted55 a₀).prod ≤ H := by omega
  refine ⟨hy,hl,hs,?_,fun _ hn => k_whole h.room hm hu hn,hf,
    fun _ _ hd => gap83 h.room hb hd hm hu hf⟩
  intro p hp
  exact whole_prime h hm hu hs (mem_filter.mp hp).2 (mem_Ico.mp (mem_filter.mp hp).1).2

end MX83

