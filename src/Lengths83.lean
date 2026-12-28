import Halves83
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
open MX49 (ε)
def jBase (e : Ax) := (low e).u
structure Lengths (H : ℕ) (e : Ax) (r : Bool) (d : ℕ) (z b v : ℝ) : Prop where
  big : 4 ≤ H
  tiny : logb H 2 ≤ ε
  q : 1/2-2*ε ≤ logb H (Qs d).n ∧ logb H (Qs d).n ≤ 1/2+2*ε
  box : MXB72.BBox 0 z b v
  smallJ : z ≤ 9/50
  Jl : z-2*ε ≤ logb H (jBase e)
  Jh : logb H (jBase e) ≤ z
  Kl : b-4*ε ≤ logb H (kBase e r)
  Kh : logb H (kBase e r) ≤ b+ε
  Ml : v-2*ε ≤ logb H (m0 e)
  Mh : logb H (m0 e) ≤ v
  mq : m0 e ≤ (Qs d).n
  rate : logScale H^400 ≤ (↑(kBase e r*jBase e):ℝ)/(Qs d).n

theorem lengths83 (s : MX49.Small H B) (hy : Setup H t B e a₀)
    (ht : t ≤ H/2) (hd : d ∈ bands (moduli H X B)) (r : Bool) :
    Lengths H e r d (slope a₀ a₀.u) (slope a₀ a₀.j+slope a₀ a₀.k) (slope a₀ a₀.v) := by
  obtain ⟨hm,hl,hu⟩ := mem_filter.mp hy.live
  obtain ⟨⟨a,b⟩,c,f⟩ := MX19.tile_mem.mp hm
  have hc := hy.box
  have h₁ := hc.total
  have h₂ := hc.loJ
  have h₃ := hc.nonneg
  have h₄ := hc.jk
  have hv : 0≤slope a₀ a₀.j := div_nonneg
    (log_nonneg (by exact_mod_cast (mem_filter.mp f).2.1.le)) (log_nonneg (by
      exact_mod_cast (show 1≤a₀.prod by have := (MX71.axes hm).1;omega)))
  have hk : 0≤slope a₀ a₀.k := div_nonneg
    (log_nonneg (by exact_mod_cast (mem_filter.mp c).2.1.le)) (log_nonneg (by
      exact_mod_cast (show 1≤a₀.prod by have := (MX71.axes hm).1;omega)))
  have step {j l : ℕ} (h : j ∈ MX19.roughAxis H l (2*l)) (hz : 0 ≤ slope a₀ j)
      (hz' : slope a₀ j ≤ 1) :
      slope a₀ j-2*ε ≤ logb H l ∧ logb H l ≤ slope a₀ j := by
    obtain ⟨hj,hk⟩ := mem_Ico.mp (mem_filter.mp h).1
    exact s.drift hl (hu.trans ht) (by omega) hj hk hz hz'
  have hj := step (j:=a₀.u) (l:=jBase e) a (by linarith) (by linarith)
  have h₅ := step (j:=a₀.v) (l:=m0 e) b h₃ (by linarith)
  have h₆ := step (j:=a₀.k) (l:=(low e).k) c hk (by linarith)
  have h₇ := step (j:=a₀.j) (l:=(low e).j) f hv (by linarith)
  have hq := s.qlog (Q:=moduli H X B) (fun q hq => (mem_filter.mp hq).2.1) (MX48.moduli_gt H X B) hd
  have hg := half_gap hy hd r
  refine ⟨s.big,s.tinyR,hq,hc,hy.short,hj.1,hj.2,?_,?_,h₅.1,h₅.2,hg.1,hg.2⟩
  all_goals
    have hkp : 0 < (low e).k := by unfold low MX48.row;positivity
    have hjp : 0 < (low e).j := by unfold low MX48.row;positivity
    have he := s.tinyR
    have hp : 0 ≤ logb H 2 := logb_nonneg s.bigR (by norm_num)
    cases r <;> simp (disch := positivity) only
      [kBase, Bool.false_eq_true, if_false, if_true,kStart,Nat.cast_mul,Nat.cast_ofNat,logb_mul]
      <;> unfold ε at * <;> linarith

end MX83

