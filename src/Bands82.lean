import Ready82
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

abbrev Index := Bool × Fin 3 × Fin 3
def slot (N v : ℕ) : Fin 3 :=
  if v ≤ N^2 then 0 else if v ≤ 2*N^2 then 1 else 2
def rate (N : ℕ) (x : Fin 3) : ℝ :=
  if x=0 then (N:ℝ)^2/2 else if x=1 then (N:ℝ)^2 else 2*(N:ℝ)^2
def index82 (N : ℕ) (a : Key) : Index :=
  (decide (0<a.2.2),slot N a.2.1,slot N a.1)

theorem bounds_slot (hn : 2≤N) (hl : N^2 ≤ v) (hh : v ≤ (2*N)^2) :
    rate N (slot N v) < v ∧ (v:ℝ) ≤ 2 * rate N (slot N v) := by
  have ha : (2:ℝ)≤N := by exact_mod_cast hn
  have hb : (N:ℝ)^2 ≤ v := by exact_mod_cast hl
  have hc : (v:ℝ) ≤ (2*N)^2 := by exact_mod_cast hh
  unfold slot
  split
  next h =>
    have hu : (v:ℝ) ≤ (N:ℝ)^2 := by exact_mod_cast h
    norm_num [rate]
    constructor <;> nlinarith
  next h =>
    have hu : (N:ℝ)^2 < v := by exact_mod_cast lt_of_not_ge h
    split
    next h' =>
      have hd : (v:ℝ) ≤ 2*(N:ℝ)^2 := by exact_mod_cast h'
      simpa [rate] using And.intro hu hd
    next h' =>
      have hd : 2*(N:ℝ)^2 < v := by exact_mod_cast lt_of_not_ge h'
      rw [rate,if_neg (by decide : (2:Fin 3) ≠ 0),if_neg (by decide : (2:Fin 3) ≠ 1)]
      exact ⟨hd,by linarith⟩

theorem rate_range (hn : 2≤N) (x : Fin 3) :
    1≤ rate N x ∧ rate N x ≤ 2*(N:ℝ)^2 := by
  have ha : (2:ℝ)≤N := by exact_mod_cast hn
  unfold rate; split_ifs <;> constructor <;> nlinarith

def strand (K : Finset Key) (N : ℕ) (j : Index) :=
  K.filter fun a => index82 N a = j

theorem pick18 (X N : ℕ) (z : Block) (K : Finset Key) (F : Key → ℂ) :
    ∃ j : Index, (five X z K F).re ≤ 18 * ‖five X z (strand K N j) F‖ := by
  have he : five X z K F = ∑ j : Index, five X z (strand K N j) F :=
    (sum_fiberwise_of_maps_to (s:=K) (t:=univ) (g:=index82 N)
      (fun a _ => mem_univ _) (fun a => F a*inner82 X z a)).symm
  obtain ⟨j,_,hj⟩ := exists_max_image (univ : Finset Index)
    (fun j => ‖five X z (strand K N j) F‖) univ_nonempty
  refine ⟨j,?_⟩
  apply (Complex.re_le_norm _).trans
  rw [he]
  apply (norm_sum_le ..).trans
  exact (sum_le_sum hj).trans_eq (by simp [Index])

end MX82

