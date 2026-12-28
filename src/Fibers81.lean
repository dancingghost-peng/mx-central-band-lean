import Pivot81
open Finset Filter
noncomputable section
namespace MX81
open MX Real MX79
open MX80
open scoped FourierTransform ComplexConjugate
open MX53 (tau tn)
open MX76 (Env slack76 environs)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
variable {H X M N m n p q r g t a b k s w v l u i j d : ℕ}
variable {P Q S : Finset ℕ} {G A B U : ℝ} {c f : ℕ → ℝ}
variable {x y x' y' : Trip} {z z' : Trip × Trip} {D : Finset (Trip × Trip)}

theorem count_map {A B : Type} [DecidableEq B] {P : Finset A} {Q : Finset B}
    (F : A → B) (hf : ∀ z ∈ P, F z ∈ Q) :
    (P.card:ℝ) = ∑ a ∈ Q, ((P.filter (fun z => F z = a)).card:ℝ) := by
  simpa only [sum_const,nsmul_eq_mul,mul_one] using
    (sum_fiberwise_of_maps_to (s:=P) (t:=Q) (g:=F) hf (fun _ => (1:ℝ))).symm

theorem mult_bound (hn : 0<N) (hu : 0≤U) (hd : ∀ z ∈ D, Pair X N b q d S U z)
    (hr : ∀ z ∈ D, ∀ w ∈ D, rank q d z=rank q d w) :
    (D.card:ℝ) ≤ 8*U ∧ ((∀ z ∈ D, ¬twin z) → (D.card:ℝ) ≤ 4*(1+2*U/N)) := by
  have he (a : Bool × Bool) :=
    fiber hn hu (D:=D.filter (fun z => sortKey z=a))
      (fun z hz => hd z (mem_filter.mp hz).1)
      (fun z hz w hw => hr z (mem_filter.mp hz).1 w (mem_filter.mp hw).1)
      (fun z hz w hw => (mem_filter.mp hz).2.trans (mem_filter.mp hw).2.symm)
  rw [count_map (P:=D) (Q:=univ) sortKey (fun z _ => mem_univ _)]
  constructor
  · apply (sum_le_sum (s:=univ) (fun a _ => (he a).2.1)).trans
    rw [sum_const,nsmul_eq_mul,show (univ : Finset (Bool × Bool)).card=4 by decide];push_cast;exact le_of_eq (by ring)
  intro ht
  apply (sum_le_sum (s:=univ) (fun a _ => (he a).2.2 (fun z hz => ht z (mem_filter.mp hz).1))).trans
  rw [sum_const,nsmul_eq_mul,show (univ : Finset (Bool × Bool)).card=4 by decide];norm_num

def chosen (q d : ℕ) (D : Finset Duo) (a : Key) :=
  @Finset.filter Duo (fun z => rank q d z=a) (fun _ => Classical.propDecidable _) D

theorem chosen_eq (q d : ℕ) (D : Finset Duo) (a : Key) :
    chosen q d D a = D.filter (fun z => rank q d z=a) := by
  ext z
  simp only [chosen,mem_filter]

def push (q d : ℕ) (D : Finset Duo) (W : Duo → ℂ) (a : Key) :=
  ∑ z ∈ chosen q d D a, W z

theorem energy_regular (hn : 0<N) (hu : 0≤U) (hd : ∀ z ∈ D, Pair X N b q d S U z)
    (ht : ∀ z ∈ D, ¬twin z) (W : Duo → ℂ) (hw : ∀ z ∈ D, ‖W z‖ ≤ 1) (K : Finset Key) :
    ∑ a ∈ K, ‖push q d D W a‖^2 ≤ 4*(1+2*U/N)*D.card := by
  unfold push
  refine MX65.energy65 D K (rank q d) W hw (D:=4*(1+2*U/N)) (by positivity) ?_
  intro a _
  change ((chosen q d D a).card:ℝ) ≤ _
  rw [chosen_eq]
  exact (mult_bound hn hu (D:=D.filter (fun z => rank q d z=a))
    (fun z hz => hd z (mem_filter.mp hz).1)
    (fun z hz y hy => (mem_filter.mp hz).2.trans (mem_filter.mp hy).2.symm)).2
      (fun z hz => ht z (mem_filter.mp hz).1)

theorem energy_basic (hn : 0<N) (hu : 0≤U) (hd : ∀ z ∈ D, Pair X N b q d S U z)
    (W : Duo → ℂ) (hw : ∀ z ∈ D, ‖W z‖ ≤ 1) (K : Finset Key) :
    ∑ a ∈ K, ‖push q d D W a‖^2 ≤ 8*U*D.card := by
  unfold push
  refine MX65.energy65 D K (rank q d) W hw (D:=8*U) (by positivity) ?_
  intro a _
  change ((chosen q d D a).card:ℝ) ≤ _
  rw [chosen_eq]
  exact (mult_bound hn hu (D:=D.filter (fun z => rank q d z=a))
    (fun z hz => hd z (mem_filter.mp hz).1)
    (fun z hz y hy => (mem_filter.mp hz).2.trans (mem_filter.mp hy).2.symm)).1

end MX81

